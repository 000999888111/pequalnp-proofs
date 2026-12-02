import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_126977__k12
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
def w0 : Nat := 12297829382473034410
def w1 : Nat := 14757395258967641292
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18374966859414961920
def w4 : Nat := 12249977906276641280
def w5 : Nat := 18446742978492890880
def w6 : Nat := 6196765072216249600
def w7 : Nat := 12321754025354570240
def w8 : Nat := 18446649520004508160
def w9 : Nat := 6196671613727866880
def w10 : Nat := 18446462603027742720
def w11 : Nat := 280375465148160
def w12 : Nat := 71776119077928960
def w13 : Nat := 47851476196393130
def w14 : Nat := 6124988953138320640
def w15 : Nat := 12297828652328593920
def w16 : Nat := 6148914326164296960
def w17 : Nat := 187647121205930
def w18 : Nat := 723401728380766730
def w19 : Nat := 18432388630850633676
def w20 : Nat := 15914838024376868060
def w21 : Nat := 18085043209519168250
def w22 : Nat := 3472328296227680304
def w23 : Nat := 9838263505978427528
def w24 : Nat := 2459565876494606882
def w25 : Nat := 17940362863843014904
def w26 : Nat := 14178673876263027908
def w27 : Nat := 4919131752989213764
def w28 : Nat := 14699973487531969536
def w29 : Nat := 18014673391583296000
def w30 : Nat := 12610271374108307200
def w31 : Nat := 3526372316402430192
def w32 : Nat := 17197820544983690922
def w33 : Nat := 17149969068787297792
def w34 : Nat := 12731870419501494448
def w35 : Nat := 13474975696904305408
def w36 : Nat := 13889313184910721216
def w37 : Nat := 3674993371882992384
def w38 : Nat := 17294086455919964160
def w39 : Nat := 5764695485306654720
def w40 : Nat := 5787213827046133840
def w41 : Nat := 868082074056920076
def w42 : Nat := 1080880403494997760
def w43 : Nat := 11596945995831746800
def w44 : Nat := 16927600444109941482
def w45 : Nat := 4539697694678990592
def w46 : Nat := 12587190073825341102
def w47 : Nat := 17510262536618963712
def w48 : Nat := 2497847057451721386
def w49 : Nat := 18226345803934399728
def w50 : Nat := 18062524867779689130
def w51 : Nat := 768438411859724970
def w52 : Nat := 12658122850304700330
def w53 : Nat := 10127624197330734220
def w54 : Nat := 11574427654092267680
def w55 : Nat := 18442521884633399280
def w56 : Nat := 14902075604643794638
def w57 : Nat := 18446727516610621680
def w58 : Nat := 17207390840222969548
def w59 : Nat := 18446738511726902000
def w60 : Nat := 14757397466580831950
def w61 : Nat := 18082228416801733360
def w62 : Nat := 11038065953290
def w63 : Nat := 12297818344407081120
def w64 : Nat := 18446551594750136560
def w65 : Nat := 1085097030588500480
def w66 : Nat := 6196760605450260720
def w67 : Nat := 18216212550151634124
def w68 : Nat := 18432385332315749580
def w69 : Nat := 18446639212082995360
def w70 : Nat := 5832250510525092080
def w71 : Nat := 18229723555195321596
def w72 : Nat := 18446515585744318512
def w73 : Nat := 18446726485818470400
def w74 : Nat := 264913582878960
def w75 : Nat := 18446740762289765628
def w76 : Nat := 3689345503322124336
def w77 : Nat := 18374950366740541440
def w78 : Nat := 16492674420480
def w79 : Nat := 1085086035472220160
def w80 : Nat := 12249801984416156160
def w81 : Nat := 6125175870115086080
def w82 : Nat := 17063273453090303180
def w83 : Nat := 12249940522881288192
def w84 : Nat := 17361588498421825728
def w85 : Nat := 14700029562624999168
def w86 : Nat := 18229670572478745804
def w87 : Nat := 1081144286285725440
def w88 : Nat := 17361376567555522560
def w89 : Nat := 12297652773417781770
def w90 : Nat := 18374702976624234240
def w91 : Nat := 186916976765440
def w92 : Nat := 12297641735351828480
def w93 : Nat := 2449995581255328256
def w94 : Nat := 11529390970613309440
def w95 : Nat := 12249790989299875840
def w96 : Nat := 18446687779573189836
def w97 : Nat := 3689292520605548544
def w98 : Nat := 18374686483949813760
def w99 : Nat := 18446463333172183210
def w100 : Nat := 12288259087233755784
def w101 : Nat := 17348130476094714048
def w102 : Nat := 281251638476748
def w103 : Nat := 18446518678120772352
def w104 : Nat := 12297791853048793224
def w105 : Nat := 18374910784321932288
def w106 : Nat := 12252792698994076170
def w107 : Nat := 18446463633819894000
def w108 : Nat := 12297642465496268970
def w109 : Nat := 12249978636421081770
def w110 : Nat := 14771750482783227084
def w111 : Nat := 17294087486712115440
def w112 : Nat := 67555025218437360
def w113 : Nat := 3689327845852553376
def w114 : Nat := 6148820867675914240
def w115 : Nat := 6866968313454157644
def w116 : Nat := 14757311366230441984
def w117 : Nat := 14178673872961798144
def w118 : Nat := 14757395255531667456
def w119 : Nat := 3689345506758095088
def w120 : Nat := 17723248521768181920
def w121 : Nat := 18441395967546425324
def w122 : Nat := 5497853135693827148
def w123 : Nat := 12943542831852598176
def w124 : Nat := 18446639207788052480
def w125 : Nat := 13522676909374845696
def w126 : Nat := 14757311369666396288
def w127 : Nat := 18446744069414584320
def w128 : Nat := 13522818334058001312
def w129 : Nat := 14757416227856973824
def w130 : Nat := 14771666727484981280
def w131 : Nat := 12297866911897275596
def w132 : Nat := 12297866911897223168
def w133 : Nat := 12297922986990305228
def w134 : Nat := 18446515585744367856
def w135 : Nat := 227384158637774
def w136 : Nat := 227384158587402
def w137 : Nat := 281260228411342
def w138 : Nat := 18446612720724707464
def w139 : Nat := 17723342341202247680
def w140 : Nat := 868082073854803968
def w141 : Nat := 1084258154755919628
def w142 : Nat := 14902075601342564874
def w143 : Nat := 18445899635894321148
def w144 : Nat := 18229723554993205488
def w145 : Nat := 14757382009852526592
def w146 : Nat := 17072280789786094828
def w147 : Nat := 17072280785811144704
def w148 : Nat := 5497853134413758464
def w149 : Nat := 6866968313449176832
def w150 : Nat := 12943542833127686048
def w151 : Nat := 3684000712014757868
def w152 : Nat := 18396359284067467084
def w153 : Nat := 12898506148373639936
def w154 : Nat := 18420003542893920160
def w155 : Nat := 18441395967541444512
def w156 : Nat := 3684000712009777056
def w157 : Nat := 18432388630837264128
def w158 : Nat := 3674993375305596672
def w159 : Nat := 13522677046813799200
def w160 : Nat := 3684000708578784032
def w161 : Nat := 11595820078744772844
def w162 : Nat := 83892737199308
def w163 : Nat := 3689327842416599072
def w164 : Nat := 18432388626559008768
def w165 : Nat := 3674993375318966220
def w166 : Nat := 6872211557990727680
def w167 : Nat := 225176545447116
def w168 : Nat := 225176545394688
def w169 : Nat := 18446687779573137408
def w170 : Nat := 18446743854666219468
def w171 : Nat := 17072280788506026144
def w172 : Nat := 18446650104120060552
def w173 : Nat := 12297679264776069666
def w174 : Nat := 18446612720724672512
def w175 : Nat := 12297791853048758272
def w176 : Nat := 12297679264776104618
def w177 : Nat := 12297829236444146312
def w178 : Nat := 12297641881380716578
def w179 : Nat := 3472328299461538032
def w180 : Nat := 18446462809186172976
def w181 : Nat := 17709549856890028032
def w182 : Nat := 14902075601174134784
def w183 : Nat := 18432951589394120654
def w184 : Nat := 18432951585270794762
def w185 : Nat := 17709549861013353924
def w186 : Nat := 8594125127162855372
def w187 : Nat := 8608349217036894208
def w188 : Nat := 13889313181676863488
def w189 : Nat := 6144140573092896588
def w190 : Nat := 18441958917499977708
def w191 : Nat := 18394107484253257548
def w192 : Nat := 4919140583441976396
def w193 : Nat := 18422818292661682080
def w194 : Nat := 18413248040372076424
def w195 : Nat := 18446612716429770752
def w196 : Nat := 8608349214746279936
def w197 : Nat := 7378697629483820646
def w198 : Nat := 112588272723558
def w199 : Nat := 7378697628338496034
def w200 : Nat := 16204198715729174752
def w201 : Nat := 1012762419733073422
def w202 : Nat := 17216698429492559872
def w203 : Nat := 262705969688302
def w204 : Nat := 7378697631774469870
def w205 : Nat := 17651002172490708212
def w206 : Nat := 14757382013288497344
def w207 : Nat := 66429108131463404
def w208 : Nat := 1369115177760330496
def w209 : Nat := 18441395963252703232
def w210 : Nat := 21392424652505164
def w211 : Nat := 57421771435671756
def w212 : Nat := 18432388304433119104
def w213 : Nat := 71776806272696480
def w214 : Nat := 9570295239278626
def w215 : Nat := 9838263503687778304
def w216 : Nat := 2459565878785256106
def w217 : Nat := 14468034567615334600
def w218 : Nat := 18070969245931993800
def w219 : Nat := 18430136796676685764
def w220 : Nat := 13511005043687472
def w221 : Nat := 18430136796663840512
def w222 : Nat := 12649678472152395660
def w223 : Nat := 10127624194972712960
def w224 : Nat := 4919281870686178508
def w225 : Nat := 18394108034009071564
def w226 : Nat := 6144317044709195724
def w227 : Nat := 4919281869540818944
def w228 : Nat := 18422818481640243148
def w229 : Nat := 6144317044704739072
def w230 : Nat := 18422817605466914560
def w231 : Nat := 14757320196683202560
def w232 : Nat := 14757320200119158920
def w233 : Nat := 17361553176610775200
def w234 : Nat := 1085097073538173450
def w235 : Nat := 3689330053465746090
def w236 : Nat := 18432294880304474760
def w237 : Nat := 18432294876012871680
def w238 : Nat := 18432388338792857480
def w239 : Nat := 18432388338779488000
def w240 : Nat := 9838338564826909900
def w241 : Nat := 17723336826295808240
def w242 : Nat := 11574515958619894000
def w243 : Nat := 12288352837779914700
def w244 : Nat := 9838338562536243200
def w245 : Nat := 15408456810922770432
def w246 : Nat := 3038287259199220266
def w247 : Nat := 12153149036796881064
def w248 : Nat := 4340410373518458108
def w249 : Nat := 11719107999768421026
def w250 : Nat := 9982943851654580874
def w251 : Nat := 14974187289516638208
def w252 : Nat := 6158391016886304768
def w253 : Nat := 18441958926089912302
def w254 : Nat := 1084821113299406606
def w255 : Nat := 281397667364846
def w256 : Nat := 17723060866057041396
def w257 : Nat := 11578931322440163504
def w258 : Nat := 6144129543616877892
def w259 : Nat := 17578658688232845552
def w260 : Nat := 13889366167627297008
def w261 : Nat := 12731870420579447024
def w262 : Nat := 868294004923223244
def w263 : Nat := 6148909172203540560
def w264 : Nat := 13889326430589865164
def w265 : Nat := 17216961134316923562
def w266 : Nat := 16204198714651222176
def w267 : Nat := 1012762419665701386
def w268 : Nat := 17216698428347252736
def w269 : Nat := 262705969670826
def w270 : Nat := 4919131751843889152
def w271 : Nat := 3038287261355125418
def w272 : Nat := 12153149036662136992
def w273 : Nat := 9982943849498675722
def w274 : Nat := 14974187286282829824
def w275 : Nat := 17578658688434958576
def w276 : Nat := 13889366164393488624
def w277 : Nat := 732409065076558378
def w278 : Nat := 12297266423929547432
def w279 : Nat := 11574990612635754658
def w280 : Nat := 868294004721057792
def w281 : Nat := 1084522862180368332
def w282 : Nat := 18432372086636605632
def w283 : Nat := 17348147020308742092
def w284 : Nat := 17714335004508553216
def w285 : Nat := 18432372082344984576
def w286 : Nat := 18446650104120016896
def w287 : Nat := 6158391019747344384
def w288 : Nat := 17723060865972891888
def w289 : Nat := 11578931323786555632
def w290 : Nat := 3689517700586917068
def w291 : Nat := 18413248040363163392
def w292 : Nat := 7378697630629145258
def w293 : Nat := 17651002172423336176
def w294 : Nat := 18446650104120060416
def w295 : Nat := 6158391016895217664
def w296 : Nat := 17723060866056779248
def w297 : Nat := 11578931322444357872
def w298 : Nat := 3689517700586864640
def w299 : Nat := 17216958927849057516
def w300 : Nat := 3684563658532336416
def w301 : Nat := 18432388579311026112
def w302 : Nat := 17216961135462248174
def w303 : Nat := 15987178193492639744
def w304 : Nat := 18446500132451983906
def w305 : Nat := 3617008645272435450
def w306 : Nat := 15914838022018846800
def w307 : Nat := 17216923606038006988
def w308 : Nat := 17216923604892647424
def w309 : Nat := 3689330050029789730
def w310 : Nat := 18446650250148948650
def w311 : Nat := 18446650245854003200
def w312 : Nat := 18413248332429852620
def w313 : Nat := 15987159430212157440
def w314 : Nat := 18422255377067868072
def w315 : Nat := 14757170082422194176
def w316 : Nat := 14757170078986272768
def w317 : Nat := 18432107379212156928
def w318 : Nat := 3689292524041469952
def w319 : Nat := 12288259084372672512
def w320 : Nat := 6144129542186336256
def w321 : Nat := 17348130472055537664
def w322 : Nat := 1084258154503471104
def w323 : Nat := 18432107374920597504
def w324 : Nat := 281251638411264
def w325 : Nat := 18422818189582466952
def w326 : Nat := 12288259087224842752
def w327 : Nat := 6144129543612421376
def w328 : Nat := 17348130476082130944
def w329 : Nat := 1084258154755133184
def w330 : Nat := 18432107379198787584
def w331 : Nat := 281251638476544
def w332 : Nat := 18229670572276580352
def w333 : Nat := 14974412462828224512
def w334 : Nat := 3617008641903833650
def w335 : Nat := 15987159432502824140
def w336 : Nat := 14974412466062085324

def s0_T : Nat := 8391460049216894068
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [4,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 4 2 4 85 255 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 9182979761359585136
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[4,5,6,8,11,13,14],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [16,32,64,256,2048,8192,16384]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 3 7 2 4 5461 16383 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 8607636129915893620
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,16,32,256,512]
def s2_QM : List Nat := [1,2,8,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 5 4 16 69905 1048575 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 6340883283982636992
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (225176545447116,3,[0,3,2],false) := mkSlice (w := 2) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (14757395258967641292,4,[0,3,2,4],false) := mkSlice (w := 2) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_4 : SliceProp true s3_R s3_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_5 : SliceProp true s3_R s3_T (17361641481138401520,4,[0,3,1,4],false) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(225176545447116,3,[0,3,2],false),(723401728380766730,3,[1,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,3,2,4],false),(1085102592571150095,4,[0,1,3,4],false),(17361641481138401520,4,[0,3,1,4],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_5
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[6,7,8,9,10,12,17,18,19,20,21,25,26],[1,2,3,4,5,11,13,27,29])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [64,128,256,512,1024,4096,131072,262144,524288,1048576,2097152,33554432,67108864]
def s3_QM : List Nat := [2,4,8,16,32,2048,8192,134217728,536870912]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 6 6 511 13 9 512 (ofL [18049651735527937,282025808367624]) (ofL [1152921504606846975,144115188075855871]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,6,2,3,4,5,7,10,8,9,11,12,13,14,15],[16,17,18,22,19,20,21]]
def s3_d_3 : List (List Nat) := [[w4,w1,w2,w5],[w6,w1,w2,w3],[w6,w4,w1,w2],[w6,w1,w2,w5],[w7,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
theorem s3_n_3 : 5 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[w0,w1,w2,w3,w8],[w4,w0,w1,w2,w5],[w4,w1,w2,w3,w8],[w9,w4,w1,w2,w3],[w4,w1,w2,w3,w5],[w4,w1,w2,w10,w5],[w4,w1,w2,w5],[w11,w4,w1,w2,w10],[w12,w4,w1,w2,w3],[w4,w1,w2,w3,w10],[w13,w0,w1,w2,w5],[w14,w1,w2,w3,w5],[w12,w14,w1,w2,w3],[w15,w1,w2,w3,w10],[w15,w1,w2,w3,w5],[w16,w1,w2,w3,w5],[w0,w1,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 5) (nx := s3_x_3) (decHints s3_P 14 [153817408202250018]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 17 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[w4,w0,w1,w2,w3,w10],[w4,w1,w2,w3,w10],[w13,w0,w1,w2,w3,w10],[w14,w1,w2,w3,w10],[w17,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w5],[w0,w1,w2,w3,w5],[w11,w0,w1,w2,w3,w10],[w12,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 17) (nx := s3_x_4) (decHints s3_P 42 [12876267116784807954,8893202212067849395,12352066576781974283,12950299607695036859,7]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
theorem s3_n_5 : 9 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 9) (nx := s3_x_5) (decHints s3_P 44 [117252411061777475,7296749777440686856,4256659970267112805]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 15625477333024561368
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,16,128]
def s4_QM : List Nat := [2,4,32]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 3 3 8 73 511 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 17862674584841811940
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false),(71777214294589695,3,[0,2,1],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[5,6,9,10,12,15],[1,4,11])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [32,64,512,1024,4096,32768]
def s5_QM : List Nat := [2,16,2048]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 2 2 7 6 3 8 37449 262143 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_3 : List (List Nat) := [[w18,w0,w1,w3],[w0,w1,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
def s5_x_3 := toC16 s5_d_3
theorem s5_n_3 : 2 = s5_d_3.length := rfl
def s5_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 2) (nx := s5_x_3) (decHints s5_P 4 [12816]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 5 := lowSearch s5_B s5_l_4 (by decide +kernel)

def s6_T : Nat := 8536140394893047414
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,32,64]
def s6_QM : List Nat := [1,8,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_1 : List (List Nat) := [[w0,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w0,w1,w21],[w22,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [12321]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 9186357512620507004
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,3,4,5,6,8,9,11,13,14],[0,1,7,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,64,256,512,2048,8192,16384]
def s7_QM : List Nat := [1,2,128,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 15 10 4 16 73300775185 1099511627775 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [1504]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 7 3 3 8 73 511 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,1,2,5]]
def s8_d_1 : List (List Nat) := [[w23,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w23,w0,w2],[w23,w2],[w24,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 1 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 3 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 3) (nx := s8_x_2) (decHints s8_P 5 [274960]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3761688987579986996
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [4,16,32]
def s9_QM : List Nat := [1,2,8,64,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w1,w25],[w26,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w23,w1,w2],[w27,w1,w2],[w1,w2,w21],[w18,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 4490157342852136528
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[1,3,2],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (18374966859414961920,4,[1,2,0],false) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(6148914691236517205,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(3689348814741910323,3,[0,3,2],false),(18374966859414961920,4,[1,2,0],false),(17361641481138401520,3,[3,1,0],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_4
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(0,[]),(3,[(1,1,2)]),(1,[(3,0,1)]),(4,[]),(1,[(1,0,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(0,[(3,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,9,10,11,12,13],[0,1,2,3,5,7,8,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,512,1024,2048,4096,8192]
def s10_QM : List Nat := [1,2,4,8,32,128,256,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 12 12 511 7 9 512 18049651735527937 9223372036854775807 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[1,3,2,4,0,7,5,14,12,13,15,19,6,16,17,21],[22,8,9,18,20,23,24,25,26,27,11,10,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44,45,46]]
def s10_d_3 : List (List Nat) := [[w0,w28,w2,w29],[w0,w30,w28,w2],[w31,w32,w2,w3],[w28,w33,w32,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [4]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 4 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w0,w34,w1,w2,w3],[w0,w35,w1,w2,w3],[w0,w36,w1,w21,w3],[w0,w28,w2,w21,w3],[w37,w0,w2,w21,w3],[w0,w1,w38,w21,w3],[w0,w1,w2,w29,w3],[w39,w0,w1,w2,w3],[w0,w30,w1,w2,w3],[w40,w14,w1,w2,w3],[w40,w0,w36,w1,w3],[w41,w40,w0,w1,w3],[w40,w0,w28,w2,w3],[w37,w40,w0,w2,w3],[w40,w0,w1,w38,w3],[w42,w40,w0,w1,w3],[w43,w0,w1,w2,w3],[w0,w1,w44,w2,w3],[w45,w0,w1,w2,w3],[w0,w46,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 20 [1376748633658065952,131913]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w46,w1,w2,w3],[w0,w1,w2,w47,w3],[w0,w1,w32,w2,w3],[w1,w32,w2,w3],[w31,w0,w1,w2,w3],[w0,w28,w32,w2,w3],[w28,w32,w2,w3],[w48,w28,w2,w3],[w0,w28,w2,w49,w3],[w31,w0,w28,w2,w3],[w0,w1,w2,w50,w3],[w1,w38,w2,w50,w3],[w1,w2,w50,w3],[w51,w1,w38,w2,w3],[w0,w52,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 4) (nx := s10_x_3) (decHints s10_P 44 [7720330932598714962,8233723904079083442,3972388306557380530,1638]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 35 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w27,w0,w1,w2,w3],[w0,w1,w2,w21,w3],[w40,w0,w1,w2,w3],[w14,w0,w1,w2,w3],[w0,w36,w1,w2,w3],[w41,w0,w1,w2,w3],[w0,w28,w1,w2,w3],[w0,w28,w2,w3],[w37,w0,w2,w3],[w0,w1,w38,w2,w3],[w42,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 35) (nx := s10_x_4) (decHints s10_P 240 [3675941229546320688,168663242555720194,6129833759432948226,3583089663833931811,13599668789358834515,3586361403707170493,158403415550151475,2306899717197552498,9906761981112352,3467771896507666720,1243556731418100348,72059801661351200,13495672678581453824,16212974888613437761,6781505913354288641,12948045935380848579,4410464486126788653,5845308468459733557,273]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 11 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 11) (nx := s10_x_5) (decHints s10_P 26 [12694419278612628227,12760027810082032387,5]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 17870274254595946432
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,5,[1,3,2,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,9,10,12,15,17,18,19,20,25,26,31],[1,2,4,11,27])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,512,1024,4096,32768,131072,262144,524288,1048576,33554432,67108864,2147483648]
def s11_QM : List Nat := [2,4,16,2048,134217728]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 12 5 32 37191016277640225 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [2016]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 9185231595533533048
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,6,9,10,11,13,14],[1,2,7,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,512,1024,2048,8192,16384]
def s12_QM : List Nat := [2,4,128,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 15 8 4 16 286331153 4294967295 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1248]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 8970181431921507452
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [4,8,16,32,64]
def s13_QM : List Nat := [1,2,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 5 3 8 4681 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,2,3,1]]
def s13_d_1 : List (List Nat) := [[w53,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w23,w1,w2],[w27,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 1 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 2 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 2) (nx := s13_x_2) (decHints s13_P 4 [12321]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9205498103099064256
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,10,11,12,13,14],[2,3,4,5,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [64,128,1024,2048,4096,8192,16384]
def s14_QM : List Nat := [4,8,16,32,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 7 5 32 1108378657 34359738367 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2272]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 6292187640553953106
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,4,6,8,9,10],[0,2,3,5,11,13])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,16,64,256,512,1024]
def s15_QM : List Nat := [1,4,8,32,2048,8192]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 18407618454937206644
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [4,16,32,256,512,2048]
def s16_QM : List Nat := [1,2,8,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 6 4 16 1118481 16777215 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 8597502876133128016
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[4,6,8,9,10,13],[0,5,11])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide +kernel)
def s17_PM : List Nat := [16,64,256,512,1024,8192]
def s17_QM : List Nat := [1,32,2048]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 6 3 8 37449 262143 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := []
def s17_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 9173972424663793488
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,6,8,10,12,13],[0,5,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [16,64,256,1024,4096,8192]
def s18_QM : List Nat := [1,32,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 7 6 3 8 37449 262143 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 9187166564200177488
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,21,23),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (12297829382473034410,4,[2,1,3,4],false) := mkSlice (w := 1) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (56294136361779,3,[0,2,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(12297829382473034410,4,[2,1,3,4],false),(71777214294589695,4,[0,1,2,4],false),(56294136361779,3,[0,2,3],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[4,6,8,9,11,12,16,19,21,22,25,29],[0,3,5,13,23,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [16,64,256,512,2048,4096,65536,524288,2097152,4194304,33554432,536870912]
def s19_QM : List Nat := [1,8,32,8192,8388608,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 63 12 6 64 (ofL [18300341342965825,65]) (ofL [1152921504606846975,4095]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[5,0,1,3,2,6,4]]
def s19_d_3 : List (List Nat) := [[w54,w1,w55,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w54,w1,w2,w3,w10],[w0,w1,w2,w55,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 2 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [59601816993825]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 6877101567236923248
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,32,64,256,512,1024,4096]
def s20_QM : List Nat := [1,4,128,8192]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 7 4 16 17895697 268435455 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 6879244034363620352
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,7,[1,2,4,3],false) := mkSlice (w := 1) s21_B s10_B s10_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,7,[1,2,4,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[10,12,15,17,18,20,21,27,28,30],[2,4,8,19,23,29,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [1024,4096,32768,131072,262144,1048576,2097152,134217728,268435456,1073741824]
def s21_QM : List Nat := [4,16,256,524288,8388608,536870912,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [110560]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 17852541331059046336
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[6,9,10,13,15],[2,4,11])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide)) (by decide +kernel)
def s22_PM : List Nat := [64,512,1024,8192,32768]
def s22_QM : List Nat := [4,16,2048]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 7 5 3 8 4681 32767 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := []
def s22_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 4566437061558484560
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (281470681808895,7,[0,1,2,3],false) := mkSlice (w := 0) s23_B s10_B s10_L (by decide +kernel)
def s23_Z : List SliceD := [(281470681808895,7,[0,1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[4,9,10,11,13,16,19,22,24,28],[0,3,5,8,15,23,30])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [16,512,1024,2048,8192,65536,524288,4194304,16777216,268435456]
def s23_QM : List Nat := [1,8,32,256,32768,8388608,1073741824]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 127 10 7 128 9295997013522923649 (ofL [1152921504606846975,1023]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [110560]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T : Nat := 8608199088459380598
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
def s24_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,4,5,6,8,9,10],[0,3,7,11])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,16,32,64,256,512,1024]
def s24_QM : List Nat := [1,8,128,2048]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 8 4 16 286331153 4294967295 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2784]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 15564677810327967744
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide +kernel)
def s25_PM : List Nat := [2048,4096,16384]
def s25_QM : List Nat := [8,64,256,512,1024,8192]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 63 3 6 64 4161 262143 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3 : List (List Nat) := [[w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 6881322592376938096
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (280375465148160,4,[0,2,1],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s26_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (56294136361779,4,[0,3,2],false) := mkSlice (w := 0) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s26_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (47851476196393130,3,[1,2,4],false) := mkSlice (w := 1) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(280375465148160,4,[0,2,1],false),(3689348814741910323,5,[0,3,2,4],false),(187647121205930,4,[1,2,3],false),(3674993371882992384,4,[0,2,4],false),(2459565876494606882,4,[2,3,4],false),(56294136361779,4,[0,3,2],false),(71777214294589695,4,[0,1,2,4],false),(12297829382473034410,5,[2,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(47851476196393130,3,[1,2,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_9
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,2)]),(4,[]),(2,[(3,0,1)]),(5,[]),(6,[]),(0,[(1,0,2)]),(7,[]),(0,[(1,1,2)]),(8,[]),(9,[]),(3,[(1,1,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[5,6,9,10,12,16,18,19,21,22,24,25,27,28,30],[1,2,3,7,8,13,23,29,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [32,64,512,1024,4096,65536,262144,524288,2097152,4194304,16777216,33554432,134217728,268435456,1073741824]
def s26_QM : List Nat := [2,4,8,128,256,8192,8388608,536870912,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 15 15 511 15 9 512 (ofL [18049651735527937,144397213884223496,64]) (ofL [1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,3,2,1,10,7,5,8,15,16,17,18,20,19,23,24],[12,21,22,25,26,30,37,4,29,32,27,28,31,13,35,36],[44,6,9,11,33,34,38,39,14,40,41,42,43]]
def s26_d_3 : List (List Nat) := [[w54,w56,w3,w57],[w54,w58,w3,w57],[w54,w1,w3,w59],[w54,w60,w3,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 4 = s26_d_3.length := rfl
def s26_d_4 : List (List Nat) := [[w54,w56,w2,w3,w10],[w18,w54,w1,w3,w57],[w54,w58,w2,w3,w10],[w54,w1,w61,w3,w10],[w54,w1,w2,w3,w8],[w54,w4,w1,w3,w57],[w62,w54,w1,w3,w57],[w18,w0,w56,w3,w57],[w0,w56,w2,w3,w57],[w18,w63,w1,w3,w57],[w0,w58,w2,w3,w57],[w0,w1,w2,w3,w59],[w0,w1,w2,w3,w64],[w65,w0,w1,w2,w3],[w66,w0,w1,w2,w3],[w0,w2,w67,w3,w57],[w0,w60,w2,w3,w57],[w0,w2,w3,w68,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 4) (nx := s26_x_3) (decHints s26_P 14 [840352386485234056]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 18 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w18,w54,w1,w2,w3,w10],[w54,w0,w1,w2,w3,w69],[w0,w1,w2,w3,w69],[w54,w4,w1,w2,w3,w10],[w54,w0,w1,w2,w3,w57],[w54,w0,w1,w3,w57],[w18,w0,w56,w2,w3,w10],[w0,w56,w2,w3,w10],[w18,w0,w1,w2,w3,w57],[w18,w0,w1,w3,w57],[w0,w58,w2,w3,w10],[w0,w1,w2,w61,w3,w10],[w70,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w8],[w4,w0,w1,w2,w3,w57],[w0,w1,w2,w71,w3,w57],[w0,w1,w2,w3,w72],[w22,w0,w1,w2,w3,w57],[w0,w2,w67,w3,w10],[w0,w1,w2,w3,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 18) (nx := s26_x_4) (decHints s26_P 80 [2428197462285093251,4065380591399217554,8874788623161714811,13192845021885956299,12752857804574234568,125460554009320226,487691350352]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w0,w1,w38,w2,w3,w57],[w42,w0,w1,w2,w3,w57],[w74,w0,w1,w2,w3,w57],[w63,w0,w1,w2,w3,w57],[w62,w0,w1,w2,w3,w57],[w0,w1,w2,w3,w57,w75],[w76,w0,w1,w2,w3,w57],[w0,w1,w2,w77,w3,w57],[w78,w0,w1,w2,w3,w57],[w0,w1,w2,w3,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 18) (nx := s26_x_4) (decHints s26_P 19 [6247145538326824363,2229739]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5 : List (List Nat) := (s26_d_5_0 ++ s26_d_5_1)
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append s26_l_5_0 s26_l_5_1)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 30 = s26_d_5.length := rfl
def s26_d_6 : List (List Nat) := [[w54,w0,w1,w2,w3,w10],[w18,w0,w1,w2,w3,w10],[w4,w0,w1,w2,w3,w10],[w0,w1,w2,w71,w3,w10],[w22,w0,w1,w2,w3,w10],[w0,w1,w38,w2,w3,w10],[w42,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w57],[w0,w1,w2,w3,w57],[w74,w0,w1,w2,w3,w10],[w79,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 30) (nx := s26_x_5) (decHints s26_P 313 [11713986975533261640,12845404442180452386,7384608934199434018,4920184931261826099,7389113086971785787,54166637107590963,13192842196632159774,3869492881763008781,382839046741897563,6174468156939789382,5851079384705815836,1413128851982606003,1233435169576653075,3536218804865481841,13912025043663066897,382878819597427204,12686666404280161107,2644653235954823771,13090647778743419099,17165982579294302,3622055309252493388,2475866745974293333,16167399158844361648,98573905]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 11 = s26_d_6.length := rfl
def s26_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 11) (nx := s26_x_6) (decHints s26_P 42 [4773887392325580355,1946490805345267891,1192051696297077521,16]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 6341059205843122112
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12249977906276641280,3,[2,4,1],true) := mkSlice (w := 9) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (187647121205930,3,[1,2,3],false) := mkSlice (w := 1) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (11574427654092267680,4,[3,4,1],false) := mkSlice (w := 5) s27_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s27_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (9838263505978427528,3,[3,4,2],false) := mkSlice (w := 3) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (723401728380766730,3,[1,3,4],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
def s27_Z : List SliceD := [(12249977906276641280,3,[2,4,1],true),(187647121205930,3,[1,2,3],false),(2459565876494606882,4,[2,3,4],false),(11574427654092267680,4,[3,4,1],false),(3472328296227680304,4,[0,3,4],false),(868082074056920076,3,[0,3,4],false),(9838263505978427528,3,[3,4,2],false),(723401728380766730,3,[1,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_7
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(4,[(0,0,1)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[6,7,8,9,10,12,13,14,15,17,18,19,20,21,23,25,26,28],[1,2,3,4,5,11,27,29,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [64,128,256,512,1024,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,8388608,33554432,67108864,268435456]
def s27_QM : List Nat := [2,4,8,16,32,2048,134217728,536870912,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 9 9 511 18 9 512 (ofL [18049651735527937,144397213884223496,8606744640]) (ofL [1152921504606846975,1152921504606846975,4398046511103]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[4,2,0,1,3,5,9,20,11,17,18,19,12,21,22,23],[10,13,14,15,16,7,24,25,26,27,29,30,46,49,50,51],[6,8,28,31,32,33,34,35,36,37,38,39,40,41,42,43],[44,45,47,48,52,53,54,55,56]]
def s27_d_3 : List (List Nat) := [[w80,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 1 = s27_d_3.length := rfl
def s27_d_4 : List (List Nat) := [[w81,w4,w1,w2,w10],[w4,w82,w2,w3,w10],[w83,w1,w2,w3,w10],[w4,w1,w84,w3,w10],[w4,w85,w1,w2,w10],[w4,w2,w67,w3,w10],[w4,w2,w86,w3,w10],[w87,w4,w1,w2,w10],[w4,w1,w88,w2,w5],[w80,w1,w2,w3,w10],[w74,w4,w1,w2,w5],[w11,w4,w1,w2,w10],[w89,w1,w2,w3,w5],[w12,w89,w1,w2,w3],[w0,w1,w2,w90,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 1) (nx := s27_x_3) (decHints s27_P 2 [486]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 15 = s27_d_4.length := rfl
def s27_d_5_0 : List (List Nat) := [[w91,w0,w1,w2,w3,w10],[w4,w92,w1,w2,w3,w10],[w17,w4,w1,w2,w3,w10],[w11,w4,w0,w1,w2,w10],[w93,w4,w1,w2,w3,w10],[w94,w4,w1,w2,w3,w10],[w95,w4,w1,w2,w3,w10],[w91,w4,w1,w2,w3,w10],[w37,w4,w1,w2,w3,w10],[w4,w1,w2,w3,w10,w96],[w97,w4,w1,w2,w3,w10],[w4,w1,w38,w2,w3,w10],[w4,w1,w88,w2,w3,w10],[w74,w4,w1,w2,w3,w10],[w4,w1,w2,w98,w3,w10],[w4,w1,w2,w10,w5],[w11,w4,w1,w2,w3,w10],[w11,w4,w1,w2,w10],[w4,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w99]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 15) (nx := s27_x_4) (decHints s27_P 49 [2756584575805302306,1779339027885533219,8122574148173207986,7838615343394]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w11,w13,w0,w1,w2,w10],[w11,w14,w1,w2,w3,w10],[w81,w0,w1,w2,w3,w10],[w100,w1,w2,w3,w10],[w0,w1,w101,w3,w10],[w102,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w103],[w104,w1,w2,w3,w10],[w0,w1,w84,w3,w10],[w0,w1,w2,w105,w3,w10],[w0,w85,w1,w2,w3,w10],[w0,w2,w67,w3,w10],[w0,w1,w2,w3,w10,w73],[w106,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w107],[w0,w2,w86,w3,w10],[w87,w0,w1,w2,w3,w10],[w0,w1,w88,w2,w3,w5],[w89,w1,w2,w3,w10],[w0,w1,w2,w90,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 15) (nx := s27_x_4) (decHints s27_P 57 [9367577530931220855,7717005946775097436,10030942780427828053,4263690217174794323,307226]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w74,w0,w1,w2,w3,w5],[w74,w12,w0,w1,w2,w3],[w11,w0,w1,w2,w3,w10],[w15,w1,w2,w3,w10],[w108,w0,w1,w2,w3,w10],[w109,w1,w2,w3,w10],[w0,w110,w2,w3,w10],[w0,w1,w111,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 15) (nx := s27_x_4) (decHints s27_P 13 [3611349255814400811,482]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := (s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2))
def s27_x_5 := toC16 s27_d_5
theorem s27_n_5 : 48 = s27_d_5.length := rfl
def s27_d_6 : List (List Nat) := [[w4,w0,w1,w2,w3,w10],[w4,w1,w2,w3,w10],[w13,w0,w1,w2,w3,w10],[w14,w1,w2,w3,w10],[w92,w0,w1,w2,w3,w10],[w17,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w19,w10],[w37,w0,w1,w2,w3,w10],[w0,w1,w2,w3,w10,w96],[w97,w0,w1,w2,w3,w10],[w0,w1,w38,w2,w3,w10],[w112,w0,w1,w2,w3,w10],[w0,w1,w88,w2,w3,w10],[w74,w0,w1,w2,w3,w10],[w0,w1,w2,w98,w3,w10],[w0,w1,w2,w3,w10,w5],[w11,w0,w1,w2,w3,w10],[w12,w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 48) (nx := s27_x_5) (decHints s27_P 465 [2748059164268892178,1563049379395355105,1316312328506028568,1303441627786939153,4878571860008835609,1219088111783096907,1234874437296194561,16429410848602192673,4612813086886249013,1373903224936383011,3613646136953279266,2382984891333810193,775184294246277532,14073188213765972814,11601360609626657628,3458852475524465937,10467088182038576,792647974950810081,2112193109709292289,144173656270971872,152563646999905360,4611725739411427840,233630634470453569,1460041503912415779,10169779083705926929,13835111175508657152,229771768237208514,3148616692496909061,13962568423606164798,1252647338684457042,1955181607006851245,1234604373976013771,2449996462529696289,14059713716402069504,205347]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 18 = s27_d_6.length := rfl
def s27_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 18) (nx := s27_x_6) (decHints s27_P 39 [1952334310162039056,10419931727208624491,13019971405464210336,900283]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 9178191250780552272
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (280375465148160,4,[0,1,2],false) := mkSlice (w := 8) s28_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (225176545447116,3,[0,2,3],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14355442858917939,3,[0,2,4],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (57421771435671756,3,[0,2,4],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(280375465148160,4,[0,1,2],false),(12249977906276641280,4,[1,2,4],false),(225176545447116,3,[0,2,3],false),(14355442858917939,3,[0,2,4],false),(57421771435671756,3,[0,2,4],false)]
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
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[(3,1,2)]),(0,[(3,0,2)]),(1,[]),(1,[(1,1,2)]),(0,[]),(2,[]),(3,[]),(4,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,6,10,12,13,14,17,18,19,22,24,27,29],[2,3,5,7,8,15,21,23,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,64,1024,4096,8192,16384,131072,262144,524288,4194304,16777216,134217728,536870912]
def s28_QM : List Nat := [4,8,32,128,256,32768,2097152,8388608,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 9 9 511 13 9 512 (ofL [18049651735527937,282025808367624]) (ofL [1152921504606846975,144115188075855871]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[3,0,5,4,6,7,8,10,1,9,11,2,12]]
def s28_d_4 : List (List Nat) := [[w54,w1,w2,w3,w69],[w54,w1,w2,w3,w57],[w54,w1,w3,w57],[w63,w1,w2,w3,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 7 [286308481]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 4 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[w54,w1,w2,w3,w10],[w0,w1,w2,w3,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 4) (nx := s28_x_4) (decHints s28_P 22 [3721997605169797376,71443227]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 2 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 2) (nx := s28_x_5) (decHints s28_P 25 [7295275414331626208,8446733709336677]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T : Nat := 8502655086088912832
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (187647121205930,4,[1,2,3],false) := mkSlice (w := 1) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12249977906276641280,3,[2,1,4],true) := mkSlice (w := 9) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s29_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (868082074056920076,4,[0,3,4],false) := mkSlice (w := 2) s29_B s13_B s13_L (by decide +kernel)
def s29_Z : List SliceD := [(187647121205930,4,[1,2,3],false),(12249977906276641280,3,[2,1,4],true),(217020518514230019,4,[0,3,4],false),(11574427654092267680,4,[1,3,4],false),(264913582878960,4,[0,1,3],false),(868082074056920076,4,[0,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[(0,0,2)]),(2,[]),(5,[]),(4,[]),(5,[(0,0,1)]),(2,[(3,0,1)]),(5,[(3,0,1)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[6,7,9,10,11,12,13,14,17,18,19,20,23,24,26,29],[2,3,4,5,15,25,27,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [64,128,512,1024,2048,4096,8192,16384,131072,262144,524288,1048576,8388608,16777216,67108864,536870912]
def s29_QM : List Nat := [4,8,16,32,32768,33554432,134217728,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 11 11 255 16 8 256 (ofL [72340172838076673,4521260802379792,1]) (ofL [1152921504606846975,1152921504606846975,255]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[3,5,7,0,2,1,6,4,8,12,13,14,15,16,17,11],[18,9,10]]
def s29_d_5 : List (List Nat) := [[w91,w4,w1,w2,w3,w10],[w4,w36,w2,w3,w10],[w22,w4,w2,w3,w10],[w4,w1,w2,w10,w5],[w11,w4,w1,w2,w3,w10],[w11,w4,w1,w2,w10],[w4,w1,w2,w3,w10],[w15,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 50 [8575982768763176019,8607281825122747460,3594003573047842099,487427]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 8 = s29_d_5.length := rfl
def s29_d_6 : List (List Nat) := [[w4,w0,w1,w2,w3,w10],[w4,w1,w2,w3,w10],[w13,w0,w1,w2,w3,w10],[w14,w1,w2,w3,w10],[w0,w36,w2,w3,w10],[w22,w0,w2,w3,w10],[w0,w1,w2,w3,w10,w5],[w11,w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 8) (nx := s29_x_5) (decHints s29_P 206 [2536089618027536645,847723554015236,13055935594696836147,3784013817143399476,3106088819179586564,2306161942312759379,16157717009069527603,2176892415291774649,18307662578865743329,11530338828056138240,2171035341167665632,3472375725585271635,5918312729475944992,1306349973587317218,2675739829248140578,2]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
theorem s29_n_6 : 8 = s29_d_6.length := rfl
def s29_d_7 : List (List Nat) := [[w0,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 8) (nx := s29_x_6) (decHints s29_P 44 [795458502215669345,7016937046731203330,12948448304817070433,37]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def stop_T : Nat := 4263360103386644460
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14106333703424951235,7,[5,0,4,1,3],false) := mkEqSlice (src := 1) (dst := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592318504960,5,[4,1,0,3],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (264913582878960,5,[5,0,1,3],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214277877760,7,[4,2,1,0],false) := mkSlice (w := 32) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,6,[5,4,0,1,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (281470681743360,5,[0,2,1,3],false) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (1095216660735,5,[5,0,2,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (187647121205930,5,[5,1,2,3],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := mkSlice (w := 36) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18446462603027742720,6,[5,2,1,3,0],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (47851476196393130,5,[5,1,2,4],false) := mkSlice (w := 1) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14757395255531667456,3,[0,2,4],true) := mkSlice (w := 34) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,5,[5,4,1,0],false) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (14714328930390887475,8,[5,4,2,0,1],false) := mkEqSlice (src := 1) (dst := 3) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4222189076152335,4,[5,4,0,1],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (14757395256390660915,8,[4,2,1,0,3],false) := mkEqSlice (src := 1) (dst := 5) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (71777214294589695,8,[5,4,2,0,1],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,2,1,0,3],false) := mkSlice (w := 32) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (1085086035472220160,4,[5,1,3,0],false) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (6148914691236517205,4,[4,5,1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (17361376567555522560,4,[5,1,0,3],false) := mkSlice (w := 20) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (6148820867675914240,3,[5,1,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,2,3,4],false) := mkSlice (w := 33) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (361700864190383365,4,[4,5,1,3],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (6148914689804861440,3,[4,1,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,2,4,5],true) := mkSlice (w := 10) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (17361641477348724495,8,[2,4,1,0,3],false) := mkEqSlice (src := 2) (dst := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (17298308644996116495,8,[5,4,0,1,2],false) := mkEqSlice (src := 2) (dst := 3) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (14757226376558555955,7,[5,2,1,0,3],false) := mkEqSlice (src := 1) (dst := 4) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (18374687579166474495,8,[5,2,0,1,3],false) := mkEqSlice (src := 3) (dst := 4) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (5787213827046133840,4,[4,5,1,3],false) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
def stop_Z : List SliceD := [(14106333703424951235,7,[5,0,4,1,3],false),(1085102592318504960,5,[4,1,0,3],false),(264913582878960,5,[5,0,1,3],false),(71777214277877760,7,[4,2,1,0],false),(1085102592571150095,6,[5,4,0,1,3],false),(281470681743360,5,[0,2,1,3],false),(1095216660735,5,[5,0,2,1],false),(187647121205930,5,[5,1,2,3],false),(17361641477096079360,5,[1,4,0,3],false),(18446462603027742720,6,[5,2,1,3,0],false),(47851476196393130,5,[5,1,2,4],false),(14757395255531667456,3,[0,2,4],true),(67555025218437360,5,[5,4,1,0],false),(14714328930390887475,8,[5,4,2,0,1],false),(4222189076152335,4,[5,4,0,1],false),(14757395256390660915,8,[4,2,1,0,3],false),(71777214294589695,8,[5,4,2,0,1],false),(18446744069414584320,8,[4,2,1,0,3],false),(1085086035472220160,4,[5,1,3,0],false),(6148914691236517205,4,[4,5,1,3],false),(17361376567555522560,4,[5,1,0,3],false),(6148820867675914240,3,[5,1,3],false),(12297829379609722880,5,[1,2,3,4],false),(361700864190383365,4,[4,5,1,3],false),(6148914689804861440,3,[4,1,3],false),(14699973487531969536,4,[0,2,4,5],true),(17361641477348724495,8,[2,4,1,0,3],false),(17298308644996116495,8,[5,4,0,1,2],false),(14757226376558555955,7,[5,2,1,0,3],false),(18374687579166474495,8,[5,2,0,1,3],false),(5787213827046133840,4,[4,5,1,3],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,3,4),(0,0,3)]),(1,[(3,1,3)]),(2,[(1,2,3),(0,0,2)]),(3,[(3,1,3),(0,1,3)]),(4,[(0,0,3),(1,3,4)]),(2,[(3,2,3),(1,4,1)]),(5,[(0,0,1),(3,2,3)]),(6,[(0,1,2),(3,0,3)]),(7,[(0,0,1),(1,1,3)]),(8,[(3,0,3)]),(9,[(0,0,2),(1,2,3)]),(10,[(0,0,1),(1,1,3)]),(7,[(0,0,1)]),(3,[(0,2,3),(1,4,0)]),(3,[(0,2,3),(3,4,0)]),(11,[]),(12,[(3,0,2)]),(3,[(2,2,3),(3,4,1)]),(13,[(3,2,3),(0,0,4)]),(7,[]),(4,[]),(14,[]),(3,[(0,1,3),(1,4,0)]),(1,[]),(3,[(0,1,3),(3,4,0)]),(15,[(0,1,3),(1,2,4)]),(3,[(0,1,3),(2,1,2)]),(2,[(1,2,3)]),(2,[(0,0,2)]),(16,[(0,2,3)]),(17,[(0,1,3)]),(1,[(1,1,3)]),(10,[]),(4,[(1,3,4)]),(7,[(0,0,2)]),(18,[]),(7,[(1,2,3)]),(1,[(2,0,2)]),(19,[]),(20,[(1,2,3)]),(6,[(0,1,2)]),(10,[(1,2,3)]),(2,[(3,2,3)]),(20,[]),(19,[(0,0,1)]),(7,[(3,2,3)]),(3,[(0,0,3),(0,1,3)]),(21,[]),(5,[(0,0,1)]),(3,[(2,0,3),(0,1,3)]),(3,[(0,1,3),(1,2,3)]),(3,[(0,1,3),(2,2,3)]),(3,[(0,1,3),(0,0,2)]),(3,[(0,1,3),(2,0,2)]),(7,[(1,1,3)]),(17,[(3,1,3),(0,1,3)]),(8,[(1,0,3)]),(8,[(2,0,1)]),(12,[(3,1,2)]),(16,[(3,2,3)]),(3,[(3,1,3),(1,2,3)]),(3,[(3,1,3),(2,2,3)]),(3,[(3,1,3),(0,0,2)]),(3,[(3,1,3),(2,0,2)]),(3,[(0,0,2),(0,4,3)]),(3,[(0,0,3),(0,0,2)]),(22,[(3,0,2)]),(3,[(3,0,2),(2,4,3)]),(3,[(1,0,3),(0,4,1)]),(3,[(2,0,3),(3,4,2)]),(3,[(2,0,3),(3,4,1)]),(3,[(0,0,2),(2,4,3)]),(3,[(2,0,3),(2,0,2)]),(3,[(2,0,1),(0,0,2)]),(13,[(0,2,3),(0,0,4)]),(23,[]),(3,[(0,2,3)]),(10,[(1,1,3)]),(2,[]),(24,[]),(9,[(1,2,3)]),(9,[(0,0,2)]),(7,[(3,1,3)]),(25,[]),(3,[(2,2,3)]),(17,[(0,2,3),(3,2,4)]),(3,[(0,1,3)]),(10,[(0,0,1)]),(17,[]),(15,[(0,1,2),(1,2,4)]),(4,[(0,0,3)]),(17,[(3,2,3),(0,2,3)]),(15,[(3,1,3),(1,2,4)]),(17,[(0,2,3),(1,2,3)]),(17,[(3,2,3),(2,2,3)]),(22,[(1,0,2)]),(13,[(3,3,4),(0,0,4)]),(13,[(3,2,4),(0,0,4)]),(15,[(2,2,3),(1,2,4)]),(0,[]),(26,[(0,0,3),(1,5,2)]),(27,[(1,3,4),(2,2,4)]),(15,[(3,1,3)]),(27,[(0,0,3),(1,3,4)]),(16,[]),(3,[(0,1,3),(3,4,2)]),(26,[(0,0,3),(1,5,1)]),(12,[(1,1,3)]),(15,[(0,1,3),(0,0,3)]),(27,[(2,2,4),(3,5,3)]),(13,[(0,2,3),(0,1,3)]),(26,[(0,0,3),(0,0,2)]),(26,[(0,0,3),(1,2,4)]),(27,[(0,0,3),(2,2,4)]),(16,[(3,2,3),(0,2,3)]),(1,[(0,0,2)]),(15,[(2,0,3),(0,1,3)]),(15,[(3,2,4),(0,1,3)]),(13,[(2,1,3),(0,2,3)]),(27,[(3,3,4),(2,2,4)]),(16,[(0,0,4),(3,2,3)]),(26,[(1,2,4),(0,0,2)]),(12,[(0,0,2)]),(26,[(2,0,2),(1,5,1)]),(26,[(2,0,2),(1,2,4)]),(26,[(2,0,2),(0,0,2)]),(8,[]),(12,[]),(16,[(2,2,3),(3,0,4)]),(28,[(0,0,2)]),(29,[(0,0,3),(1,3,4)]),(3,[(0,0,3),(3,4,2)]),(22,[(1,0,3)]),(17,[(1,0,3),(3,2,4)]),(16,[(1,1,3),(3,0,4)]),(17,[(3,0,3),(3,2,4)]),(16,[(3,1,3),(3,0,4)]),(30,[]),(3,[(0,1,2),(3,4,3)]),(3,[(3,1,2)]),(16,[(0,2,4),(3,0,4)]),(3,[(0,1,2)]),(3,[(2,1,2),(1,4,0)]),(3,[(2,1,2),(3,4,0)]),(3,[(3,2,3)]),(3,[(1,2,3)]),(3,[(3,0,2)]),(3,[(0,0,2)]),(3,[(2,1,2)]),(16,[(0,1,2),(3,0,4)]),(16,[(3,1,2),(3,0,4)]),(3,[(2,0,2)]),(9,[(1,3,4)]),(17,[(1,0,2),(3,0,2)]),(22,[(3,0,3)]),(3,[(2,0,2),(3,4,1)]),(3,[(1,0,1),(0,4,3)]),(15,[(1,0,1),(0,5,3)]),(13,[(1,1,2),(0,5,3)]),(2,[(1,1,3)]),(17,[(0,1,3),(0,2,3)]),(9,[]),(13,[(0,2,3)]),(13,[(3,2,3)]),(16,[(0,2,3),(1,1,4)]),(15,[(0,2,3)]),(13,[(0,3,4)]),(13,[(3,1,4)]),(16,[(3,1,4),(0,2,3)]),(13,[(0,0,4)]),(15,[(0,1,2)]),(15,[(3,1,2)]),(15,[(1,2,4)]),(22,[]),(17,[(3,2,3),(1,5,0)]),(15,[(0,1,3)]),(17,[(0,1,3),(3,0,2)]),(15,[(3,0,2)]),(13,[(0,2,4)]),(13,[(3,3,4)]),(15,[(2,2,3)]),(13,[(3,2,4)]),(27,[(1,3,4)]),(26,[(0,0,3)]),(27,[(2,2,4)]),(27,[(2,3,4)]),(27,[(0,0,3)]),(17,[(0,1,3),(1,0,2)]),(26,[(0,0,2)]),(26,[(2,0,2)]),(3,[(3,1,3)]),(26,[(1,2,4)]),(16,[(3,2,3),(1,1,4)]),(17,[(3,1,3),(1,0,2)]),(17,[(3,1,3),(3,0,2)]),(16,[(3,1,4),(3,2,3)]),(17,[(0,0,3),(1,5,2)]),(29,[(1,3,4)]),(17,[(1,2,4),(0,0,3)]),(17,[(0,0,3),(3,0,2)]),(29,[(2,3,4)]),(16,[(3,1,4),(0,1,3)]),(29,[(0,0,3)]),(16,[(0,1,3),(0,0,4)]),(17,[(3,0,3),(1,2,4)]),(16,[(3,1,3),(0,0,4)]),(16,[(0,2,4),(3,5,3)]),(16,[(2,2,4),(3,5,3)]),(16,[(0,0,4)]),(17,[(1,0,2),(0,0,2)]),(17,[(1,0,2),(0,5,3)]),(16,[(1,1,4),(0,5,3)]),(17,[(3,0,2),(3,5,3)]),(16,[(3,1,4),(3,5,3)]),(3,[(1,0,2)]),(16,[(0,1,2),(0,0,4)]),(16,[(3,1,2),(0,0,4)]),(16,[(0,1,2),(3,5,4)]),(13,[]),(15,[]),(27,[]),(17,[(3,1,3)]),(26,[]),(16,[(0,1,3)]),(29,[]),(17,[(0,0,3)]),(16,[(3,1,3)]),(17,[(3,0,3)]),(17,[(1,2,4)]),(16,[(0,1,2)]),(16,[(3,1,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,5,6,7,8,9,12,15,17,18,19,21,22,23,24,26,28,30,31,35,37,38,40,41,42,43,45,46,49,51,53,56,57,59,60,61],[0,1,4,16,20,33,36,39,47,48,50,52,54,55,58,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,32,64,128,256,512,4096,32768,131072,262144,524288,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,2147483648,34359738368,137438953472,274877906944,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,562949953421312,2251799813685248,9007199254740992,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952]
def stop_QM : List Nat := [1,2,16,65536,1048576,8589934592,68719476736,549755813888,140737488355328,281474976710656,1125899906842624,4503599627370496,18014398509481984,36028797018963968,288230376151711744,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 231 231 131071 37 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640,562954248421376,144116287595872320,281477124210688,72058143797936160,140738562105344,36029071898968080,4096]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,536870911]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[19,20,78,15,2,27,28,32,3,23,8,35,4,12,83,90],[33,38,104,88,86,21,59,29,76,31,75,10,54,30,13,146],[81,55,144,126,87,127,9,1,48,161,40,80,16,56,95,139],[43,14,147,46,84,122,173,0,74,42,49,102,120,51,162,25],[130,208,231,77,121,141,190,232,36,253,256,66,79,115,151,50],[137,188,234,252,254,257,160,214,239,245,317,114,145,236,240,246],[250,255,258,273,299,99,103,238,242,243,244,298,316,321,131,148],[228,241,248,277,34,300,301,324,338,164,176,235,247,249,251,274],[279,293,315,340,367,368,395,233,17,259,260,261,264,269,270,276],[289,294,295,296,303,41,312,314,323,325,326,344,52,358,376,393],[394,108,168,169,237,266,267,275,278,37,306,318,334,335,347,354],[356,357,362,369,370,397,110,129,142,172,187,22,262,268,271,272],[280,281,282,290,291,292,297,304,307,308,313,319,328,329,336,337],[339,341,343,346,348,353,355,364,371,372,375,389,391,520,18,24],[265,283,286,288,302,305,309,320,331,342,352,359,377,378,387,398],[399,92,113,183,184,263,284,285,287,310,311,330,332,333,349,351],[361,363,365,366,57,373,374,379,380,384,385]]
def stop_d_2 : List (List Nat) := [[w113,w114,w115],[w115,w63,w116]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
def stop_x_2 := toC16 stop_d_2
theorem stop_n_2 : 2 = stop_d_2.length := rfl
def stop_d_3_0 : List (List Nat) := [[w0,w117,w19,w69],[w115,w63,w118,w10],[w119,w115,w0,w10],[w118,w120,w121,w10],[w122,w63,w116,w3],[w54,w92,w116,w19],[w92,w123,w1,w124],[w54,w125,w1,w124],[w114,w115,w118,w69],[w113,w114,w54,w19],[w113,w115,w0,w10],[w115,w63,w126,w127],[w115,w63,w118,w69],[w115,w63,w1,w124],[w54,w63,w116,w19],[w63,w123,w1,w124],[w54,w128,w1,w124],[w115,w0,w116,w69],[w115,w0,w129,w69],[w113,w115,w0,w69]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 5 [1987018316900111]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3_1 : List (List Nat) := [[w54,w0,w130,w19],[w54,w131,w118,w19],[w54,w132,w118,w19],[w54,w133,w118,w19],[w0,w117,w19,w134],[w135,w0,w117,w19],[w136,w0,w117,w19],[w137,w0,w117,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 0 []) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ stop_d_3_1)
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 stop_l_3_1)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 28 = stop_d_3.length := rfl
def stop_d_4_0 : List (List Nat) := [[w54,w0,w118,w19,w138],[w18,w0,w118,w19,w138],[w18,w0,w118,w121,w10],[w122,w63,w118,w3,w10],[w0,w117,w1,w3,w69],[w0,w26,w19,w69,w127],[w0,w1,w139,w19,w69],[w18,w0,w118,w19,w69],[w41,w0,w118,w19,w69],[w140,w0,w118,w19,w69],[w141,w0,w118,w19,w69],[w54,w0,w117,w19,w10],[w18,w115,w0,w118,w10],[w54,w0,w142,w19,w10],[w115,w0,w118,w71,w10],[w115,w0,w118,w143,w10],[w115,w0,w118,w144,w10],[w115,w0,w118,w10,w57],[w115,w63,w1,w10,w127],[w54,w63,w118,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 11 [1112667133036662733,5226909123836]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_1 : List (List Nat) := [[w54,w0,w145,w19,w10],[w119,w54,w0,w19,w10],[w122,w0,w118,w121,w10],[w54,w92,w118,w121,w10],[w118,w146,w120,w3,w10],[w1,w120,w121,w10,w127],[w114,w54,w118,w121,w10],[w115,w0,w118,w146,w10],[w0,w123,w118,w146,w10],[w0,w123,w1,w147,w10],[w148,w0,w118,w121,w10],[w149,w0,w118,w146,w10],[w0,w150,w118,w146,w10],[w115,w0,w118,w121,w10],[w151,w54,w0,w121,w10],[w122,w0,w118,w152,w69],[w122,w0,w123,w118,w10],[w122,w0,w153,w118,w69],[w122,w92,w118,w154,w10],[w122,w114,w118,w154,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 4 [34602089551]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_2 : List (List Nat) := [[w122,w0,w118,w155,w10],[w156,w122,w0,w118,w10],[w122,w114,w118,w3,w69],[w122,w63,w126,w3,w127],[w122,w63,w118,w3,w69],[w122,w63,w1,w3,w124],[w122,w0,w118,w19,w69],[w37,w122,w0,w118,w69],[w122,w0,w116,w3,w69],[w122,w0,w129,w3,w69],[w122,w0,w118,w157,w69],[w158,w122,w0,w118,w69],[w113,w122,w0,w3,w69],[w54,w92,w118,w152,w10],[w114,w54,w118,w152,w10],[w122,w0,w150,w118,w10],[w54,w159,w1,w10,w127],[w160,w1,w120,w10,w127],[w118,w1,w120,w154,w10],[w115,w0,w118,w154,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 7 [2241390675648073499,7]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_3 : List (List Nat) := [[w161,w0,w118,w154,w10],[w54,w92,w126,w19,w127],[w54,w92,w118,w19,w69],[w54,w92,w1,w19,w124],[w54,w92,w116,w1,w3],[w37,w54,w92,w1,w124],[w162,w54,w92,w1,w3],[w114,w115,w1,w69,w127],[w163,w114,w54,w19,w127],[w114,w54,w118,w19,w69],[w113,w114,w54,w1,w3],[w115,w0,w118,w10,w69],[w54,w0,w116,w19,w10],[w113,w54,w0,w19,w10],[w0,w123,w1,w10,w124],[w115,w63,w1,w69,w127],[w54,w63,w126,w19,w127],[w54,w63,w118,w19,w69],[w54,w63,w1,w19,w124],[w63,w123,w1,w69,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 26 [2292890966634390063,7204650898288489213,18243966586717467183,17645945702628405218,4603701571553]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_4 : List (List Nat) := [[w54,w128,w1,w69,w127],[w37,w54,w63,w1,w124],[w54,w63,w116,w1,w3],[w162,w54,w63,w1,w3],[w115,w0,w118,w3,w69],[w115,w0,w118,w19,w69],[w115,w0,w1,w164,w69],[w115,w0,w126,w69,w127],[w163,w115,w0,w69,w127],[w115,w0,w118,w1,w69],[w115,w0,w118,w69],[w115,w0,w1,w124,w69],[w54,w0,w116,w19,w69],[w54,w0,w129,w19,w69],[w163,w54,w0,w19,w124],[w148,w0,w118,w19,w69],[w165,w54,w0,w19,w69],[w113,w54,w0,w19,w69],[w0,w123,w118,w1,w69],[w0,w123,w1,w124,w69]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 24 [5698447911582761183,17460301811592978928,4608014952911675362,17532456333630993399,1123233618]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_5 : List (List Nat) := [[w149,w0,w118,w1,w69],[w0,w150,w118,w1,w69],[w165,w166,w54,w0,w19],[w166,w0,w123,w118,w1],[w166,w0,w150,w118,w1],[w115,w54,w92,w118,w10],[w54,w131,w1,w19,w127],[w167,w54,w92,w118,w19],[w168,w54,w92,w118,w19],[w102,w54,w92,w118,w19],[w54,w133,w1,w19,w127],[w54,w131,w118,w1,w3],[w54,w132,w118,w1,w3],[w54,w118,w120,w19,w10],[w114,w115,w54,w118,w10],[w114,w54,w118,w19,w96],[w114,w54,w118,w19,w169],[w114,w54,w118,w19,w170],[w151,w54,w0,w19,w10],[w115,w0,w118,w171,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 16 [63016276091599887,8214019821275156982,1006871042789986804,112]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_6 : List (List Nat) := [[w54,w0,w118,w19,w172],[w54,w104,w118,w19,w10],[w54,w173,w118,w19,w10],[w54,w0,w118,w19,w174],[w54,w175,w118,w19,w10],[w54,w176,w118,w19,w10],[w54,w177,w118,w19,w10],[w54,w178,w118,w19,w10],[w104,w123,w1,w10,w127],[w173,w123,w1,w10,w127],[w0,w1,w139,w19,w72],[w18,w0,w118,w19,w72],[w179,w0,w117,w19,w10],[w18,w0,w118,w19,w134],[w18,w0,w118,w19,w180],[w0,w117,w1,w3,w134],[w0,w117,w56,w19,w10],[w135,w0,w117,w1,w3],[w135,w0,w26,w19,w127],[w135,w0,w1,w139,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 8 [17739623282156490189,7920]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_7 : List (List Nat) := [[w135,w0,w56,w139,w19],[w0,w56,w181,w19,w10],[w135,w18,w0,w118,w19],[w135,w18,w0,w182,w19],[w0,w26,w142,w19,w10],[w0,w117,w142,w19,w10],[w136,w0,w117,w1,w3],[w0,w117,w19,w183,w10],[w137,w0,w26,w19,w127],[w0,w26,w19,w184,w10],[w137,w0,w1,w139,w19],[w137,w18,w0,w118,w19],[w0,w142,w185,w19,w10],[w18,w0,w118,w19,w172],[w136,w18,w0,w118,w19],[w136,w18,w0,w142,w19],[w18,w0,w118,w19,w174],[w0,w131,w118,w2,w19],[w0,w132,w118,w2,w19],[w0,w133,w118,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 13 [16658685415132294927,2297108624704151457,9]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4_8 : List (List Nat) := [[w63,w36,w118,w19,w10],[w186,w0,w118,w2,w174],[w186,w187,w0,w118,w2],[w63,w188,w118,w19,w10],[w63,w118,w101,w19,w10],[w189,w0,w118,w2,w10],[w63,w118,w2,w190,w10],[w189,w63,w118,w2,w10],[w63,w118,w2,w191,w10],[w192,w118,w2,w193,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 28) (nx := stop_x_3) (decHints stop_P 2 [1212]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8))))
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8))))
def stop_x_4 := toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4 : 170 = stop_d_4.length := by decide +kernel
def stop_d_5_0 : List (List Nat) := [[w0,w1,w2,w194,w10,w195],[w0,w118,w1,w2,w194,w138],[w0,w1,w2,w194,w195,w138],[w196,w0,w118,w1,w2,w194],[w197,w1,w2,w3,w138,w127],[w23,w0,w118,w2,w19,w138],[w54,w0,w1,w19,w138,w127],[w54,w0,w118,w1,w3,w138],[w18,w0,w1,w19,w138,w127],[w18,w0,w118,w1,w3,w138],[w0,w118,w1,w2,w19,w138],[w0,w118,w2,w19,w138],[w0,w1,w2,w164,w19,w138],[w0,w118,w1,w2,w157,w138],[w196,w23,w0,w118,w2,w19],[w196,w0,w118,w1,w2,w19],[w196,w0,w118,w2,w19],[w196,w0,w1,w2,w164,w19],[w196,w0,w118,w1,w2,w157],[w198,w197,w1,w2,w3,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 25 [17802572048246895628,14704095500790868928,15480178443271848899,1094]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w23,w54,w0,w118,w19,w10],[w18,w23,w0,w118,w19,w10],[w199,w118,w1,w2,w3,w10],[w0,w118,w200,w19,w10],[w201,w0,w118,w19,w10],[w0,w118,w202,w2,w19],[w203,w0,w118,w2,w19],[w204,w118,w1,w2,w3,w10],[w24,w54,w0,w118,w19,w10],[w18,w24,w0,w118,w19,w10],[w0,w118,w1,w205,w19,w10],[w0,w118,w205,w19,w10],[w0,w1,w205,w164,w19,w10],[w0,w118,w1,w205,w157,w10],[w0,w34,w118,w1,w19,w10],[w0,w34,w118,w19,w10],[w0,w34,w1,w164,w19,w10],[w0,w34,w118,w1,w157,w10],[w18,w0,w118,w146,w3,w10],[w122,w0,w118,w71,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 46 [1962664003869058831,12268987678283565083,14141825940997260083,1953389045441738892,806861]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w122,w0,w118,w2,w152,w10],[w18,w122,w0,w118,w3,w10],[w122,w0,w118,w2,w19,w10],[w122,w0,w118,w144,w3,w10],[w122,w0,w118,w2,w157,w10],[w122,w0,w118,w3,w10,w57],[w122,w63,w1,w3,w10,w127],[w0,w26,w1,w3,w69,w127],[w18,w0,w1,w19,w69,w127],[w18,w0,w118,w1,w3,w69],[w41,w0,w1,w19,w69,w127],[w41,w0,w118,w1,w3,w69],[w0,w118,w1,w2,w19,w69],[w0,w118,w2,w19,w69],[w141,w0,w1,w19,w69,w127],[w0,w1,w2,w164,w19,w69],[w140,w0,w118,w1,w3,w69],[w0,w118,w1,w2,w157,w69],[w166,w0,w118,w1,w2,w19],[w166,w0,w118,w2,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 47 [1666058219051790107,18171908988380311631,13604565036071399172,3394377989861659121,13132244776991128771,5530898834277154721,20129268148]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w166,w0,w1,w2,w164,w19],[w166,w0,w118,w1,w2,w157],[w54,w0,w56,w19,w10,w127],[w54,w0,w26,w19,w10,w127],[w18,w115,w0,w1,w10,w127],[w18,w54,w0,w118,w19,w10],[w54,w0,w1,w142,w3,w10],[w18,w54,w118,w1,w19,w10],[w18,w54,w118,w19,w10],[w18,w54,w1,w164,w19,w10],[w18,w54,w118,w1,w157,w10],[w115,w0,w1,w71,w10,w127],[w54,w0,w118,w71,w19,w10],[w41,w54,w0,w118,w19,w10],[w115,w0,w118,w2,w19,w10],[w115,w0,w1,w143,w10,w127],[w115,w0,w1,w2,w164,w10],[w115,w0,w118,w1,w2,w10],[w115,w0,w118,w2,w10],[w115,w0,w1,w10,w57,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 46 [16356281248996659012,5489856044086787887,16735624369468378927,3394537628142395889,12983746754843984628,1978190405197558193,7598671]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w148,w0,w118,w2,w19,w10],[w54,w0,w118,w144,w19,w10],[w140,w54,w0,w118,w19,w10],[w54,w0,w118,w19,w143,w10],[w141,w54,w0,w118,w19,w10],[w54,w0,w118,w19,w10,w57],[w54,w63,w1,w19,w10,w127],[w54,w0,w206,w19,w10,w127],[w76,w54,w0,w19,w10,w127],[w149,w0,w118,w1,w2,w10],[w54,w63,w118,w1,w3,w10],[w119,w54,w0,w1,w3,w10],[w122,w0,w118,w146,w3,w10],[w122,w0,w1,w121,w10,w127],[w54,w92,w118,w146,w3,w10],[w54,w92,w1,w121,w10,w127],[w1,w146,w120,w3,w10,w127],[w114,w54,w118,w146,w3,w10],[w114,w54,w1,w121,w10,w127],[w115,w0,w1,w146,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 39 [3401058693684382747,3406761341650800116,17667430364633845669,9364443120143699764,3427794706719620623,2301614422297211126,29434]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w54,w0,w118,w146,w19,w10],[w0,w123,w1,w146,w10,w127],[w37,w54,w0,w118,w146,w10],[w54,w0,w118,w1,w121,w10],[w148,w0,w118,w146,w3,w10],[w54,w0,w118,w146,w157,w10],[w158,w54,w0,w118,w146,w10],[w54,w0,w118,w146,w121,w10],[w54,w0,w118,w3,w121,w10],[w54,w0,w118,w121,w10],[w207,w54,w0,w118,w3,w10],[w208,w54,w0,w118,w146,w10],[w54,w0,w1,w147,w121,w10],[w115,w0,w1,w121,w10,w127],[w54,w0,w1,w209,w121,w10],[w208,w54,w0,w1,w147,w10],[w122,w0,w1,w152,w69,w127],[w122,w54,w0,w118,w152,w10],[w122,w0,w123,w1,w10,w127],[w122,w0,w153,w1,w69,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 47 [13713336963672684335,1797040897341321649,13602893842670599963,1951731753347171569,17417020427350908699,5700173908500278244,8045397127523643839,10491]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w122,w54,w0,w153,w118,w10],[w122,w0,w118,w3,w154,w10],[w122,w92,w1,w154,w10,w127],[w122,w114,w1,w154,w10,w127],[w160,w122,w0,w1,w10,w127],[w122,w0,w118,w1,w154,w10],[w122,w0,w118,w154,w10],[w122,w114,w1,w3,w69,w127],[w122,w0,w118,w3,w10,w69],[w122,w63,w1,w3,w69,w127],[w122,w0,w1,w19,w69,w127],[w37,w122,w0,w1,w69,w127],[w122,w0,w126,w3,w69,w127],[w163,w122,w0,w3,w69,w127],[w122,w0,w118,w1,w3,w69],[w122,w0,w118,w3,w69],[w122,w0,w1,w3,w124,w69],[w122,w54,w92,w118,w3,w10],[w122,w114,w54,w118,w3,w10],[w122,w54,w0,w118,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 52 [3888618546732429083,17464879082270423131,17883656613839212341,4587837595907846257,17694454869250209208,3442705663967195011,10661901947311712504,17464803206026818655,37152564524048331]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w37,w122,w54,w0,w118,w10],[w122,w0,w118,w171,w3,w10],[w122,w54,w0,w118,w157,w10],[w158,w122,w54,w0,w118,w10],[w160,w54,w92,w1,w10,w127],[w54,w92,w118,w1,w154,w10],[w1,w120,w154,w10,w127],[w160,w114,w54,w1,w10,w127],[w114,w54,w118,w1,w154,w10],[w115,w0,w1,w154,w10,w127],[w54,w0,w118,w154,w121,w10],[w54,w0,w1,w154,w209,w10],[w161,w0,w1,w154,w10,w127],[w210,w54,w0,w118,w154,w10],[w160,w54,w0,w118,w1,w10],[w148,w0,w118,w1,w154,w10],[w54,w0,w118,w1,w155,w10],[w156,w54,w0,w118,w1,w10],[w54,w92,w1,w19,w69,w127],[w54,w92,w126,w1,w3,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 52 [17550390926696476443,6907386552426371944,18234806107859030514,8030496438733401941,3888118903772082366,13371074012013722143,1961581930832718721,17753019283426308536,692085]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w54,w92,w118,w1,w3,w69],[w54,w92,w1,w3,w124],[w114,w54,w1,w19,w69,w127],[w163,w114,w54,w1,w3,w127],[w114,w54,w118,w1,w3,w69],[w115,w0,w1,w10,w69,w127],[w54,w0,w126,w19,w10,w127],[w163,w54,w0,w19,w10,w127],[w54,w0,w118,w19,w10,w69],[w54,w0,w1,w19,w10,w124],[w0,w123,w1,w10,w69,w127],[w37,w54,w0,w1,w10,w124],[w54,w0,w116,w1,w3,w10],[w113,w54,w0,w1,w3,w10],[w162,w54,w0,w1,w3,w10],[w54,w63,w1,w19,w69,w127],[w37,w54,w63,w1,w69,w127],[w54,w63,w126,w1,w3,w127],[w54,w63,w118,w1,w3,w69],[w54,w63,w1,w3,w124]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 78 [10662622991049095007,17311758865234523743,18104333033800351634,6893033760324861859,4568051465573056761,6874178099877270266,12319784762744373193,18198962502857259103,18135970400174043064,10323640910295842795,858216720478755071,16110485139923864413,10355459650501868576,50687]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w115,w0,w1,w3,w69,w127],[w54,w0,w118,w3,w19,w69],[w54,w0,w1,w3,w164,w69],[w115,w0,w1,w19,w69,w127],[w115,w0,w1,w69,w127],[w54,w0,w126,w19,w69,w127],[w163,w54,w0,w19,w69,w127],[w54,w0,w118,w1,w19,w69],[w54,w0,w118,w19,w69],[w54,w0,w1,w164,w19,w69],[w54,w0,w1,w19,w124,w69],[w211,w54,w0,w118,w3,w69],[w0,w123,w1,w69,w127],[w37,w54,w0,w118,w1,w69],[w37,w54,w0,w1,w124,w69],[w54,w0,w1,w212,w69,w127],[w54,w0,w116,w1,w3,w69],[w54,w0,w1,w129,w3,w69],[w163,w54,w0,w1,w3,w124],[w148,w0,w118,w1,w3,w69]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 77 [8064805576191047503,18355738638479721471,576093798349400867,17955581218356854159,3394531916274146277,2589920590545940924,8367121628310075931,2602501962852859231,18066948286359927727,14973389017951395819,936026463263128768,6915546951002749791,18007073099098315005,245]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w54,w0,w118,w1,w157,w69],[w158,w54,w0,w118,w1,w69],[w113,w54,w0,w1,w3,w69],[w213,w54,w0,w1,w3,w124],[w162,w54,w0,w1,w3,w69],[w166,w54,w0,w118,w3,w19],[w166,w54,w0,w1,w3,w164],[w166,w54,w0,w118,w1,w19],[w166,w54,w0,w118,w19],[w166,w54,w0,w1,w164,w19],[w211,w166,w54,w0,w118,w3],[w166,w0,w123,w1,w127],[w37,w166,w54,w0,w118,w1],[w166,w54,w0,w118,w1,w157],[w158,w166,w54,w0,w118,w1],[w115,w54,w92,w1,w10,w127],[w167,w54,w92,w1,w19,w127],[w54,w92,w118,w1,w19,w10],[w54,w92,w118,w19,w10],[w102,w54,w92,w1,w19,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 57 [8714942257022301839,12451432148826846895,1958217846839436315,2209948063030632219,9158944963721740671,4606419304565764530,11498239960926865629,5016808606002341107,35692083279]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w54,w92,w1,w164,w19,w10],[w54,w131,w1,w3,w127],[w167,w54,w92,w118,w1,w3],[w54,w92,w118,w1,w157,w10],[w168,w54,w92,w118,w1,w3],[w54,w1,w120,w19,w10,w127],[w54,w118,w1,w120,w3,w10],[w114,w115,w54,w1,w10,w127],[w114,w54,w1,w19,w96,w127],[w114,w54,w118,w1,w19,w10],[w114,w54,w118,w19,w10],[w114,w54,w1,w19,w170,w127],[w114,w54,w1,w164,w19,w10],[w114,w54,w118,w1,w3,w96],[w114,w54,w118,w1,w157,w10],[w114,w54,w118,w1,w3,w169],[w54,w0,w118,w19,w121,w10],[w54,w0,w1,w164,w121,w10],[w115,w54,w0,w118,w19,w10],[w115,w54,w0,w1,w164,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 61 [14168321069277110452,8787881863732325119,17325170811056029919,5899438368074588002,8017684968570309113,15322364487284159552,18188337512176943071,5233006905251547551,1962708928407533471,1920371781983]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w115,w54,w0,w118,w1,w10],[w115,w54,w0,w118,w10],[w54,w0,w1,w19,w172,w127],[w54,w100,w0,w118,w19,w10],[w214,w54,w0,w118,w19,w10],[w54,w104,w1,w19,w10,w127],[w54,w0,w118,w19,w10,w96],[w54,w173,w1,w19,w10,w127],[w167,w54,w0,w118,w19,w10],[w54,w0,w118,w171,w19,w10],[w148,w54,w0,w118,w19,w10],[w215,w54,w0,w118,w19,w10],[w216,w54,w0,w118,w19,w10],[w54,w0,w118,w19,w10,w169],[w168,w54,w0,w118,w19,w10],[w54,w0,w118,w19,w10,w170],[w102,w54,w0,w118,w19,w10],[w54,w177,w1,w19,w10,w127],[w54,w178,w1,w19,w10,w127],[w37,w54,w104,w1,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 59 [1983865417104323320,17991628842990435887,14957894669564582691,12648922156638031092,16076676368203161519,1150089574106644049,9199369644327716850,16115708615819466485,2807571626691896624,114879]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_13 : List (List Nat) := [[w54,w104,w118,w1,w3,w10],[w37,w54,w173,w1,w10,w127],[w54,w173,w118,w1,w3,w10],[w54,w0,w118,w1,w3,w174],[w149,w54,w0,w118,w1,w10],[w54,w175,w118,w1,w3,w10],[w54,w176,w118,w1,w3,w10],[w0,w217,w118,w2,w19,w10],[w0,w118,w2,w218,w19,w10],[w0,w117,w1,w2,w219,w10],[w0,w117,w26,w2,w19,w10],[w0,w26,w118,w2,w19,w10],[w0,w26,w2,w164,w19,w10],[w18,w0,w36,w118,w19,w10],[w0,w36,w1,w142,w3,w10],[w18,w0,w1,w19,w72,w127],[w18,w0,w118,w1,w3,w72],[w18,w22,w0,w118,w19,w10],[w0,w118,w2,w185,w19,w10],[w0,w1,w2,w181,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 33 [17890543607809441711,13566114761174527768,8644043540042894548,4920257875036045261]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_14 : List (List Nat) := [[w0,w142,w2,w19,w10],[w18,w0,w188,w118,w19,w10],[w18,w179,w0,w118,w19,w10],[w18,w0,w118,w101,w19,w10],[w220,w18,w0,w118,w19,w10],[w0,w188,w1,w142,w3,w10],[w136,w0,w1,w142,w2,w3],[w18,w0,w118,w1,w3,w134],[w0,w117,w1,w2,w157,w10],[w0,w117,w1,w56,w3,w10],[w0,w26,w56,w19,w10,w127],[w135,w0,w26,w1,w3,w127],[w0,w1,w56,w139,w19,w10],[w0,w56,w139,w19,w10],[w135,w0,w1,w56,w139,w3],[w135,w0,w1,w139,w3],[w18,w0,w118,w56,w19,w10],[w135,w18,w0,w1,w19,w127],[w0,w56,w185,w19,w10,w127],[w135,w18,w0,w56,w19,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 58 [18141417616881962799,4383265715412311916,11887620017981721843,9894276415502154063,16041780044771948927,11311440949727451634,18072744436047935871,11495436535641767815,48381]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_15 : List (List Nat) := [[w18,w0,w182,w56,w19,w10],[w18,w0,w56,w164,w19,w10],[w135,w18,w0,w118,w1,w3],[w135,w18,w0,w1,w182,w3],[w18,w0,w117,w1,w219,w10],[w0,w26,w1,w142,w3,w10],[w18,w0,w117,w26,w19,w10],[w0,w117,w1,w142,w3,w10],[w18,w0,w117,w1,w221,w10],[w18,w0,w117,w1,w19,w10],[w18,w0,w117,w19,w10],[w18,w0,w26,w118,w19,w10],[w0,w26,w19,w183,w10,w127],[w18,w0,w26,w164,w19,w10],[w0,w1,w139,w19,w183,w10],[w18,w0,w1,w181,w19,w10],[w18,w0,w118,w19,w183,w10],[w137,w18,w0,w1,w19,w127],[w18,w0,w118,w185,w19,w10],[w18,w0,w1,w19,w172,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 58 [14962357545867364687,18014292167363634426,5282513177445910863,4918703985798608060,14768076939316895164,18262623712643599823,14980975619769890025,17806668266732985852,3975268420]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_16 : List (List Nat) := [[w18,w100,w0,w118,w19,w10],[w214,w18,w0,w118,w19,w10],[w18,w0,w118,w19,w10,w96],[w167,w18,w0,w118,w19,w10],[w18,w0,w1,w142,w19,w10],[w18,w0,w118,w142,w19,w10],[w18,w0,w142,w19,w10],[w18,w0,w117,w118,w19,w10],[w18,w215,w0,w118,w19,w10],[w18,w216,w0,w118,w19,w10],[w18,w0,w118,w19,w10,w169],[w168,w18,w0,w118,w19,w10],[w18,w0,w118,w19,w10,w170],[w102,w18,w0,w118,w19,w10],[w18,w0,w1,w19,w184,w10],[w18,w0,w1,w142,w157,w10],[w136,w18,w0,w118,w1,w3],[w136,w18,w0,w1,w142,w3],[w18,w0,w117,w1,w157,w10],[w18,w0,w118,w1,w3,w174]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 36 [8038819519981571791,16087824679784402755,14138754719787028337,18316385166589890043,18432982537015915277,4119989444379]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_17 : List (List Nat) := [[w53,w0,w118,w2,w19,w10],[w0,w222,w118,w2,w19,w10],[w223,w0,w118,w2,w19,w10],[w224,w0,w118,w2,w225,w10],[w224,w0,w118,w2,w19,w10],[w224,w0,w118,w2,w157,w10],[w226,w0,w118,w2,w19,w10],[w226,w0,w1,w2,w164,w10],[w226,w0,w118,w1,w2,w10],[w226,w0,w118,w2,w10],[w0,w131,w1,w2,w19,w127],[w167,w92,w0,w118,w2,w19],[w227,w0,w118,w2,w19,w10],[w168,w92,w0,w118,w2,w19],[w102,w92,w0,w118,w2,w19],[w0,w133,w1,w2,w19,w127],[w0,w131,w1,w2,w228,w127],[w0,w131,w118,w1,w2,w3],[w229,w0,w118,w1,w2,w10],[w0,w132,w118,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 29 [9358279865847531724,17312083069024869876,7502422618344054538,2368726406921159923,790275651090246399]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_18 : List (List Nat) := [[w168,w0,w118,w1,w2,w230],[w0,w231,w1,w2,w19,w10],[w0,w232,w118,w2,w19,w10],[w0,w231,w232,w2,w19,w10],[w0,w231,w2,w19,w10],[w0,w232,w2,w164,w19,w10],[w0,w118,w1,w233,w19,w10],[w234,w0,w118,w1,w19,w10],[w0,w231,w118,w2,w19,w10],[w235,w0,w2,w19,w10],[w0,w118,w233,w19,w10],[w234,w0,w118,w19,w10],[w0,w118,w2,w236,w19,w10],[w0,w1,w233,w164,w19,w10],[w234,w0,w1,w164,w19,w10],[w0,w1,w2,w237,w19,w10],[w0,w231,w1,w2,w238,w10],[w0,w231,w1,w2,w239,w10],[w0,w231,w1,w2,w157,w10],[w0,w118,w1,w233,w157,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 53 [13843797704045622236,14559068929849765536,13889136146558618784,4674679532956584096,12738609511351300532,7426705985]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_19 : List (List Nat) := [[w234,w0,w118,w1,w157,w10],[w240,w0,w118,w2,w19,w10],[w0,w118,w1,w241,w19,w10],[w0,w118,w241,w19,w10],[w0,w1,w241,w164,w19,w10],[w0,w118,w1,w241,w157,w10],[w242,w0,w118,w1,w19,w10],[w242,w0,w118,w19,w10],[w242,w0,w1,w164,w19,w10],[w242,w0,w118,w1,w157,w10],[w243,w0,w118,w2,w19,w10],[w114,w0,w118,w2,w19,w96],[w244,w0,w118,w2,w19,w10],[w114,w0,w118,w2,w19,w169],[w114,w0,w118,w2,w19,w170],[w0,w1,w245,w2,w19,w10],[w246,w0,w118,w2,w19,w10],[w0,w36,w118,w19,w10,w57],[w63,w36,w1,w19,w10,w127],[w63,w36,w118,w1,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 45 [14142574465694883652,1007896232502510043,17618608769354450020,789608637390708617,9515536050745635711,17415242544848156740,26]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_20 : List (List Nat) := [[w119,w0,w36,w1,w3,w10],[w247,w0,w118,w2,w19,w10],[w248,w0,w118,w1,w3,w10],[w249,w0,w118,w2,w19,w10],[w41,w0,w118,w1,w3,w134],[w250,w0,w118,w2,w19,w10],[w0,w118,w2,w19,w72],[w0,w118,w251,w2,w19],[w100,w0,w118,w2,w19,w172],[w0,w118,w1,w2,w19,w172],[w0,w118,w2,w19,w172],[w0,w1,w2,w164,w19,w172],[w252,w100,w0,w118,w2,w19],[w252,w0,w118,w1,w2,w19],[w252,w0,w118,w2,w19],[w252,w0,w1,w2,w164,w19],[w141,w0,w118,w2,w253,w10],[w254,w0,w118,w19,w10],[w255,w0,w118,w2,w19],[w0,w118,w1,w256,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 53 [12806043278815009667,1959545005078706161,12316488251858369732,7875182133856975932,14067734351379018861,11]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_21 : List (List Nat) := [[w0,w118,w256,w19,w10],[w0,w1,w256,w164,w19,w10],[w257,w0,w118,w1,w19,w10],[w257,w0,w118,w19,w10],[w257,w0,w1,w164,w19,w10],[w258,w0,w118,w2,w143,w10],[w141,w258,w0,w118,w2,w10],[w104,w0,w118,w2,w19,w10],[w173,w0,w118,w2,w19,w10],[w167,w79,w0,w118,w2,w19],[w0,w118,w259,w19,w10],[w0,w260,w118,w19,w10],[w0,w118,w1,w2,w19,w174],[w187,w0,w118,w1,w2,w19],[w0,w261,w118,w1,w19,w10],[w262,w0,w118,w2,w19,w10],[w63,w118,w1,w2,w19,w10],[w263,w118,w1,w2,w19,w10],[w0,w206,w118,w2,w19,w10],[w0,w264,w118,w2,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 45 [16264904828188902536,18082168068768070849,12917240568381483679,1944372818468916289,50545298500]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_22 : List (List Nat) := [[w186,w215,w0,w118,w2,w10],[w215,w0,w118,w2,w19,w174],[w0,w118,w2,w19,w174],[w187,w215,w0,w118,w2,w19],[w187,w0,w118,w2,w19],[w0,w188,w265,w2,w19,w10],[w0,w118,w266,w19,w10],[w267,w0,w118,w19,w10],[w0,w118,w268,w2,w19],[w269,w0,w118,w2,w19],[w0,w261,w118,w19,w10],[w270,w0,w188,w2,w19,w10],[w179,w270,w0,w2,w19,w10],[w271,w0,w118,w2,w19,w10],[w0,w188,w118,w19,w10,w57],[w272,w0,w118,w2,w19,w10],[w273,w0,w118,w2,w19,w10],[w0,w118,w2,w19,w134],[w0,w118,w274,w2,w19],[w175,w0,w118,w2,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 90 [5224702538636451640,17350693967246390399,14738105017345655878,12295350093774696883,12806129828315214916,14226620002791128257,13277808803616359243,1960258546495517105,13398422262244983219]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_23 : List (List Nat) := [[w176,w0,w118,w2,w19,w10],[w168,w79,w0,w118,w2,w19],[w0,w118,w275,w19,w10],[w0,w276,w118,w19,w10],[w277,w0,w118,w2,w19,w10],[w0,w118,w101,w19,w10,w57],[w278,w0,w118,w2,w19,w10],[w279,w0,w118,w2,w19,w10],[w280,w0,w118,w2,w19,w10],[w281,w0,w118,w2,w19,w10],[w63,w0,w118,w2,w19,w10],[w63,w118,w2,w19,w10],[w263,w118,w2,w19,w10],[w119,w0,w2,w19,w10],[w0,w118,w2,w282,w19,w10],[w0,w118,w283,w2,w19,w10],[w102,w79,w0,w118,w2,w19],[w177,w0,w118,w2,w19,w10],[w178,w0,w118,w2,w19,w10],[w0,w1,w2,w284,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 83 [13566049661718754687,4908708931824792605,13277750913708388792,5976765446479203393,17585514184224091972,2182925358454260822,2252793996033958924,883224785359998024,1114588799]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_24 : List (List Nat) := [[w63,w1,w101,w19,w10,w127],[w189,w0,w1,w2,w10,w127],[w63,w1,w2,w190,w10,w127],[w189,w63,w1,w2,w10,w127],[w63,w1,w2,w164,w19,w10],[w263,w1,w2,w164,w19,w10],[w0,w145,w206,w2,w19,w10],[w0,w206,w2,w164,w19,w10],[w0,w1,w2,w285,w19,w10],[w0,w1,w2,w164,w19,w286],[w287,w0,w1,w2,w164,w19],[w0,w1,w288,w164,w19,w10],[w289,w0,w1,w164,w19,w10],[w290,w0,w118,w1,w2,w3],[w167,w0,w118,w1,w275,w3],[w0,w118,w1,w2,w291,w174],[w187,w0,w118,w1,w2,w291],[w0,w118,w1,w2,w157,w174],[w187,w0,w118,w1,w2,w157],[w292,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_24 : LevelN true stop_T 5 stop_d_5_24 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 20 [4921302444557597519,14126722323353191612,832]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_25 : List (List Nat) := [[w0,w261,w118,w1,w157,w10],[w0,w118,w1,w293,w157,w10],[w63,w188,w118,w1,w3,w10],[w119,w0,w188,w1,w3,w10],[w140,w0,w118,w1,w3,w134],[w0,w118,w1,w2,w157,w294],[w295,w0,w118,w1,w2,w157],[w0,w118,w1,w296,w157,w10],[w297,w0,w118,w1,w157,w10],[w63,w118,w1,w2,w157,w10],[w263,w118,w1,w2,w157,w10],[w0,w145,w1,w2,w157,w10],[w298,w0,w118,w1,w2,w3],[w168,w0,w118,w1,w275,w3],[w192,w0,w118,w2,w3,w10],[w63,w118,w299,w2,w3,w10],[w192,w63,w118,w2,w3,w10],[w63,w118,w1,w2,w193,w10],[w192,w1,w2,w193,w10,w127],[w300,w63,w1,w2,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_25 : LevelN true stop_T 5 stop_d_5_25 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 28 [4903356995965010971,13810285868729254939,16116114300871450101,360533200440636672]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_26 : List (List Nat) := [[w0,w145,w1,w2,w301,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_26 : LevelN true stop_T 5 stop_d_5_26 := levelStep_fast (nl := 170) (nx := stop_x_4) (decHints stop_P 2 [72]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12)))) ++ (((stop_d_5_13 ++ (stop_d_5_14 ++ stop_d_5_15)) ++ ((stop_d_5_16 ++ stop_d_5_17) ++ (stop_d_5_18 ++ stop_d_5_19))) ++ ((stop_d_5_20 ++ (stop_d_5_21 ++ stop_d_5_22)) ++ ((stop_d_5_23 ++ stop_d_5_24) ++ (stop_d_5_25 ++ stop_d_5_26)))))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_13 (LevelN_append stop_l_5_14 stop_l_5_15)) (LevelN_append (LevelN_append stop_l_5_16 stop_l_5_17) (LevelN_append stop_l_5_18 stop_l_5_19))) (LevelN_append (LevelN_append stop_l_5_20 (LevelN_append stop_l_5_21 stop_l_5_22)) (LevelN_append (LevelN_append stop_l_5_23 stop_l_5_24) (LevelN_append stop_l_5_25 stop_l_5_26)))))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 521 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w0,w1,w2,w194,w10,w138,w127],[w0,w1,w2,w194,w138,w127],[w196,w0,w1,w2,w194,w127],[w23,w0,w118,w1,w2,w194,w10],[w23,w0,w1,w2,w3,w10,w195],[w23,w1,w302,w2,w3,w138,w127],[w23,w0,w1,w2,w19,w138,w127],[w23,w0,w118,w1,w2,w3,w138],[w23,w0,w1,w2,w3,w195,w138],[w54,w0,w1,w3,w138,w127],[w18,w0,w1,w3,w138,w127],[w0,w1,w2,w19,w138,w127],[w0,w118,w1,w2,w3,w138],[w196,w23,w0,w1,w2,w19,w127],[w196,w23,w0,w118,w1,w2,w3],[w196,w0,w1,w2,w19,w127],[w196,w0,w118,w1,w2,w3],[w197,w23,w1,w2,w3,w10,w127],[w197,w1,w2,w3,w10,w127],[w23,w54,w0,w1,w19,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 142 [1117160742382843663,7740311292170531788,8213456907633032917,1082256651220094939,2519267840963522392,12830310064937225295,797695889978781446,17775825385140808459,17714294641261023185,17420160919769259926,4387337009298881635,4337806670629125133,4351591894712528700,14852630837897448751,17100666268147347955,4570429133658796028,15154574110232045271,8338087954592121590,17814898117492867151,55516310]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w23,w54,w0,w118,w1,w3,w10],[w18,w23,w0,w1,w19,w10,w127],[w18,w23,w0,w118,w1,w3,w10],[w23,w0,w118,w1,w2,w19,w10],[w23,w0,w118,w2,w19,w10],[w23,w0,w1,w2,w164,w19,w10],[w23,w118,w1,w265,w2,w3,w10],[w216,w23,w118,w1,w2,w3,w10],[w23,w0,w118,w1,w2,w157,w10],[w0,w36,w302,w2,w19,w10,w127],[w41,w0,w118,w302,w2,w3,w10],[w0,w118,w302,w2,w19,w10],[w0,w1,w200,w19,w10,w127],[w201,w0,w1,w19,w10,w127],[w0,w1,w202,w2,w19,w127],[w203,w0,w1,w2,w19,w127],[w215,w118,w1,w302,w2,w3,w10],[w0,w118,w1,w200,w3,w10],[w201,w0,w118,w1,w3,w10],[w0,w118,w1,w202,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 190 [6710208753679136989,9363746905285916703,6128822073380043226,11248659379871537971,16280738254895117469,16083341576275956980,18282151456421033296,2665901858387178464,16876311312171226587,2241565693704813106,5369321761486621257,8627713030377615119,12924024624497426099,16384925813845048254,3742758709862168433,17429953048740311893,10863460433561857793,4163894086240351033,14065793577593359179,3737104107288945401,1798375569212262]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w203,w0,w118,w1,w2,w3],[w0,w1,w303,w2,w3,w10,w304],[w24,w54,w0,w1,w19,w10,w127],[w24,w54,w0,w118,w1,w3,w10],[w18,w24,w0,w1,w19,w10,w127],[w18,w24,w0,w118,w1,w3,w10],[w24,w0,w118,w2,w19,w10],[w24,w215,w118,w1,w2,w3,w10],[w24,w270,w118,w1,w2,w3,w10],[w0,w1,w205,w19,w10,w127],[w0,w118,w1,w205,w3,w10],[w0,w34,w1,w19,w10,w127],[w0,w34,w118,w1,w3,w10],[w246,w27,w1,w2,w3,w10,w127],[w27,w0,w36,w71,w3,w10,w127],[w27,w0,w36,w2,w19,w10,w127],[w27,w0,w118,w2,w71,w3,w10],[w27,w249,w1,w2,w3,w10,w127],[w41,w27,w0,w118,w2,w3,w10],[w27,w0,w1,w2,w3,w72,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 119 [17997284619319192363,4755325616444906657,18172270739644714575,4215848920468534260,4562116680753398939,17574468502517943070,6610355943277338592,6040401938368296821,7402999060274981877,14538058972406595935,16959139431749237945,7794864226261973615,17703602798473059915,5427432729647673300,2405167418112782907,701361]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w22,w27,w0,w2,w19,w10,w127],[w27,w0,w118,w1,w2,w19,w10],[w27,w0,w118,w2,w19,w10],[w27,w0,w1,w2,w164,w19,w10],[w216,w27,w118,w1,w2,w3,w10],[w27,w0,w118,w1,w2,w157,w10],[w18,w0,w1,w146,w3,w10,w127],[w0,w118,w146,w2,w3,w10],[w122,w0,w1,w71,w3,w10,w127],[w122,w0,w1,w2,w152,w10,w127],[w18,w122,w0,w1,w3,w10,w127],[w122,w0,w1,w2,w19,w10,w127],[w122,w0,w118,w1,w2,w3,w10],[w122,w0,w118,w2,w3,w10],[w122,w0,w1,w3,w10,w57,w127],[w18,w0,w1,w3,w69,w127],[w41,w0,w1,w3,w69,w127],[w0,w1,w2,w19,w69,w127],[w0,w118,w1,w2,w3,w69],[w166,w0,w1,w2,w19,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 213 [15806210136702345439,11654674389426900794,11879275836301646068,13772273807721642570,10310414597095143162,2621340217972210098,13168542607708385887,14792974357858166260,6572424435703198451,10356966385963470715,3889101594624177588,12925202887210825775,17634232327089240308,17969608558810255176,9507103986118530573,17951946306723320927,17676349721149482509,2454861097301544869,10355479745799557632,17705072168627953047,18354049801993825128,12809852245192207291,10325605015694802613,10343358492258690501,645896530610734528,13065704139362204607,16972095250693335893,247042027]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w166,w0,w118,w1,w2,w3],[w54,w0,w1,w56,w3,w10,w127],[w54,w0,w26,w1,w3,w10,w127],[w18,w54,w0,w1,w19,w10,w127],[w18,w54,w0,w118,w1,w3,w10],[w18,w54,w1,w19,w10,w127],[w18,w54,w118,w1,w3,w10],[w54,w0,w1,w71,w19,w10,w127],[w54,w0,w118,w1,w71,w3,w10],[w41,w54,w0,w1,w19,w10,w127],[w41,w54,w0,w118,w1,w3,w10],[w115,w0,w1,w2,w19,w10,w127],[w115,w0,w1,w2,w10,w127],[w54,w0,w118,w1,w2,w19,w10],[w54,w0,w118,w2,w19,w10],[w54,w0,w1,w19,w143,w10,w127],[w141,w54,w0,w1,w19,w10,w127],[w54,w0,w1,w19,w10,w57,w127],[w54,w0,w1,w2,w164,w19,w10],[w0,w118,w1,w171,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 207 [6193768527818017638,5697135943401141423,1007169155636333318,17730105190249230294,8133367196328288044,9652714797771656688,13783533153531329423,4493672928757780359,17871391831040003675,12818982234044205202,17920938675828130020,1123078214404732931,7565161963782889348,14481200613847587983,13240228380537433947,6600860192791590647,13744963985445142159,18343076586315264437,10346441491596271466,16266930502604439996,12658195448330171121,10322727240832129867,1964725655421973672,13573598073316768607,13794421966299165937,17820686497281459706,1436823137704605163,11022471959345656031,9460717790998673983]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w148,w0,w118,w1,w2,w3,w10],[w54,w0,w118,w1,w144,w3,w10],[w54,w0,w118,w1,w2,w157,w10],[w54,w0,w118,w1,w3,w10,w57],[w54,w63,w1,w3,w10,w127],[w54,w0,w206,w1,w3,w10,w127],[w76,w54,w0,w1,w3,w10,w127],[w122,w0,w1,w146,w3,w10,w127],[w54,w92,w1,w146,w3,w10,w127],[w114,w54,w1,w146,w3,w10,w127],[w54,w0,w1,w146,w19,w10,w127],[w37,w54,w0,w1,w146,w10,w127],[w54,w0,w118,w1,w146,w3,w10],[w54,w0,w118,w146,w3,w10],[w54,w0,w1,w146,w121,w10,w127],[w54,w0,w1,w3,w121,w10,w127],[w54,w0,w1,w121,w10,w127],[w207,w54,w0,w1,w3,w10,w127],[w208,w54,w0,w1,w146,w10,w127],[w54,w0,w1,w147,w146,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 165 [4278214036246353081,12968835904074366063,17730094155409153819,13276447874590327263,7719722472071431862,17343640281048068203,1007886570944077603,11486134810405973238,6910200491655164176,13205081380837437567,5120012283348457968,1138104326742301693,16081504057842323332,3241940397220136304,5415566123876450687,17983330597021728095,11494582215760977721,4587774922941262582,3199514652492561597,8024222621168099163,13452990915797902768,2161374570008483834,6582887125893245845,17493305557296000939,565113]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w122,w54,w0,w1,w152,w10,w127],[w122,w54,w0,w153,w1,w10,w127],[w122,w0,w1,w3,w154,w10,w127],[w122,w0,w1,w154,w10,w127],[w122,w0,w1,w3,w10,w69,w127],[w122,w0,w1,w3,w69,w127],[w122,w54,w92,w1,w3,w10,w127],[w122,w114,w54,w1,w3,w10,w127],[w122,w54,w0,w1,w19,w10,w127],[w37,w122,w54,w0,w1,w10,w127],[w122,w54,w0,w118,w1,w3,w10],[w122,w54,w0,w118,w3,w10],[w54,w92,w1,w154,w10,w127],[w114,w54,w1,w154,w10,w127],[w54,w0,w1,w154,w121,w10,w127],[w210,w54,w0,w1,w154,w10,w127],[w160,w54,w0,w1,w10,w127],[w54,w0,w118,w1,w154,w10],[w54,w92,w1,w3,w69,w127],[w114,w54,w1,w3,w69,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 249 [4392621105060003787,13812482656199135711,13597440140626695862,18065204373255272860,11054077966668242883,1255132928077360896,7740448613689324415,14949687758140498399,10734779204186917366,5740392149712091129,2807008108812373498,6600014051629774975,18257467397386007503,5464552584775192407,5425976555423607852,7493901042898826383,5713743620956163659,11461216561110419450,17802284630618633914,17929796638033813493,822869124672064464,11528383613157995647,864072090776185842,2161008601682738447,13456420730524530919,1005123732951970028,18212814984634608503,13240384773281726457,7491033254567878132,13801506403993209736,5753099972048854515,16171136563735948536,17345193813870309554,13295152911839534874,803594250960437424,13429530672440737803,13429465700528772848,176]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w54,w0,w1,w19,w10,w69,w127],[w37,w54,w0,w1,w10,w69,w127],[w54,w0,w126,w1,w3,w10,w127],[w163,w54,w0,w1,w3,w10,w127],[w54,w0,w118,w1,w3,w10,w69],[w213,w54,w0,w1,w3,w10,w127],[w54,w0,w1,w3,w10,w124],[w54,w63,w1,w3,w69,w127],[w54,w0,w1,w3,w19,w69,w127],[w54,w0,w1,w19,w69,w127],[w211,w54,w0,w1,w3,w69,w127],[w37,w54,w0,w1,w69,w127],[w54,w0,w126,w1,w3,w69,w127],[w163,w54,w0,w1,w3,w69,w127],[w54,w0,w118,w1,w3,w69],[w213,w54,w0,w1,w3,w69,w127],[w54,w0,w1,w3,w124,w69],[w166,w54,w0,w1,w3,w19,w127],[w166,w54,w0,w1,w19,w127],[w211,w166,w54,w0,w1,w3,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 232 [17434682150255100383,9264431494519039989,14582651354526880223,13255925350179921791,13910070227000750539,17487687686040807154,16084920487133269786,818823514598143121,795879421335125790,17960086110200697311,834275018620746013,30236046280536073,10511120516664915632,2157427158169492982,13443771699542761369,14492014859461267632,6698459373227577823,6627361305858608731,12341822935242857244,11664070275806388139,11664300955437760178,11664142626300231348,6570377447357463222,16117107610227781291,18041271801971651152,17301925565532244509,16117162737176534892,11664200991814687649,11664070275886991868,16482789666636494013,2157981667863526640,12817238071168421785,3034847470182604272,17771731045284876767,6704499878025726493,795892421932699403,795915705219031263,18132019427790922207,2157432724439907101,12817045656651741483,13453859237501017237,13742648363229847034,698585003105918462]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w37,w166,w54,w0,w1,w127],[w166,w54,w0,w118,w1,w3],[w54,w92,w1,w19,w10,w127],[w167,w54,w92,w1,w3,w127],[w54,w92,w118,w1,w3,w10],[w54,w1,w120,w3,w10,w127],[w114,w54,w1,w19,w10,w127],[w114,w54,w1,w3,w96,w127],[w114,w54,w118,w1,w3,w10],[w54,w0,w1,w19,w121,w10,w127],[w115,w54,w0,w1,w19,w10,w127],[w115,w54,w0,w1,w10,w127],[w54,w100,w0,w1,w19,w10,w127],[w214,w54,w0,w1,w19,w10,w127],[w54,w0,w1,w19,w10,w96,w127],[w167,w54,w0,w1,w19,w10,w127],[w54,w0,w118,w1,w19,w10],[w54,w0,w118,w19,w10],[w54,w0,w1,w19,w10,w170,w127],[w102,w54,w0,w1,w19,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 313 [13092785154288459435,12388819469282966202,2190071842749931501,15789053709521591883,17848292311964234207,17723337971909761821,16093458121489297887,15114607621318770609,10177042186422409432,12683475614118754517,16068855612342911200,7079619427448115121,16580838565112774239,2159068566869563604,10168035013187198844,51582348317030029,17293834695703752880,16643547061458275357,2158640284941942960,6084270866225386892,18436824139609268087,16095515286051871773,5484804560097632193,2157241589315870219,2158925217471912973,18436839157329258140,16140088654249842356,15861114786279285457,17705617577333489149,16955241105155140358,15123062388530578447,13597968644652735989,2158831367393506748,16941967534189567944,15123064996339827167,15122837534872092344,13555267332267374714,8665204760900325855,18424752900790997471,13668173153656896797,11664179127472068593,16117907679236267506,15122987393497297089,1223061026295848445,1954032212217290523,17713184118712553951,1961913528983719197,16275906669340990970,18062761489073299363,12144198416522157085,16275914899546497503,16275987191841037814,16102691896758893688,2218673471093217]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w54,w0,w1,w164,w19,w10],[w54,w104,w1,w3,w10,w127],[w54,w0,w118,w1,w3,w10,w96],[w54,w173,w1,w3,w10,w127],[w167,w54,w0,w118,w1,w3,w10],[w54,w0,w118,w1,w171,w3,w10],[w148,w54,w0,w118,w1,w3,w10],[w215,w54,w0,w118,w1,w3,w10],[w216,w54,w0,w118,w1,w3,w10],[w54,w0,w118,w1,w157,w10],[w54,w0,w118,w1,w3,w10,w169],[w168,w54,w0,w118,w1,w3,w10],[w0,w217,w1,w2,w19,w10,w127],[w0,w217,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w21,w19,w10],[w0,w118,w2,w21,w19,w10],[w0,w1,w2,w218,w19,w10,w127],[w0,w1,w2,w21,w164,w19,w10],[w305,w0,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w21,w157,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 139 [7862709706686528063,17564565810317664735,16623388654162410525,14780233463620135680,1295877665878368735,14032057412116934832,17293838422411910653,2296305831964044573,6637735057611944625,16081311837638873567,16080094625175171297,2373926830422749825,12889828988282599645,17554768543797353970,18420250233439240108,16725557536775719709,17428698689693608369,13975196495794533040,17824717325125783005,16121812571855335197,4734484566808740593,17370177182293575951,17599818797835108125,17777424]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w0,w56,w2,w19,w10,w127],[w0,w26,w1,w2,w219,w10,w127],[w0,w117,w26,w1,w2,w3,w10],[w0,w26,w1,w2,w19,w10,w127],[w0,w26,w2,w19,w10,w127],[w0,w26,w118,w1,w2,w3,w10],[w18,w0,w36,w1,w19,w10,w127],[w18,w0,w36,w118,w1,w3,w10],[w18,w0,w1,w3,w72,w127],[w18,w22,w0,w1,w19,w10,w127],[w18,w22,w0,w118,w1,w3,w10],[w0,w1,w2,w185,w19,w10,w127],[w18,w0,w118,w1,w2,w19,w10],[w18,w0,w118,w2,w19,w10],[w18,w0,w1,w101,w19,w10,w127],[w18,w0,w1,w2,w164,w19,w10],[w0,w118,w1,w142,w2,w3,w10],[w0,w1,w142,w2,w3,w10],[w18,w0,w188,w118,w1,w3,w10],[w18,w179,w0,w118,w1,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 190 [4680143242234385999,8886504992355070991,14802145281387590111,17101841101881668063,6858259982141720847,1107636958019769686,2158733667049771257,17428764383100939647,13807787937588309302,2461831965510328199,11749322919626870265,2160726027760562655,13604757776956884399,16103567086498607583,5264489089070358001,10312671417659940675,2158143530486325060,17596765033487877375,11858809624946073373,17906596751343627764,16083168114873999405,18370709786395095554,17709951656452289699,12481338368379631288,17754318788790055391,17905181562821890093,17753240297638133805,4141]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w18,w0,w118,w1,w2,w157,w10],[w0,w26,w1,w56,w3,w10,w127],[w0,w1,w56,w139,w3,w10],[w18,w0,w1,w56,w19,w10,w127],[w18,w0,w56,w19,w10,w127],[w18,w0,w118,w1,w56,w3,w10],[w135,w18,w0,w1,w56,w3,w127],[w135,w18,w0,w1,w3,w127],[w18,w0,w1,w182,w56,w3,w10],[w18,w0,w26,w1,w219,w10,w127],[w18,w0,w117,w26,w1,w3,w10],[w18,w0,w117,w1,w3,w10],[w18,w0,w26,w1,w19,w10,w127],[w18,w0,w26,w19,w10,w127],[w18,w0,w26,w118,w1,w3,w10],[w18,w0,w1,w139,w19,w10],[w18,w0,w1,w19,w183,w10,w127],[w18,w0,w1,w185,w19,w10,w127],[w18,w100,w0,w1,w19,w10,w127],[w214,w18,w0,w1,w19,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 202 [2499422250075172339,2458520782301102815,12695068042423562927,3094582944451452844,16078603476219497580,16109426436097387778,84993545641786114,17694693467922728639,13528863801605427501,17497349726808176059,3094769071475731819,17316672580831015199,16078182709387567149,3027227231074973202,17299135272620511010,17487368454500492045,18137509924340248877,7111044371028209965,1359996314102865772,3096808444626263913,1359825339800775382,15930040769326217947,13920062216472492762,3311665204711992824,16077267028201889680,16081560220852214034,12640590959129841698,16091485573253095299,2512873720438979330,15072970554902271313,3310939723291700525,17668234804746969073,13065244745226207789,2512870203383229947,3312045164434683734,130]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w18,w0,w1,w19,w10,w96,w127],[w167,w18,w0,w1,w19,w10,w127],[w18,w0,w118,w1,w19,w10],[w18,w0,w118,w19,w10],[w18,w0,w1,w19,w10,w170,w127],[w102,w18,w0,w1,w19,w10,w127],[w18,w0,w1,w164,w19,w10],[w18,w0,w118,w1,w3,w10,w96],[w167,w18,w0,w118,w1,w3,w10],[w18,w0,w118,w1,w142,w3,w10],[w18,w0,w1,w142,w3,w10],[w18,w0,w117,w118,w1,w3,w10],[w18,w215,w0,w118,w1,w3,w10],[w18,w216,w0,w118,w1,w3,w10],[w18,w0,w118,w1,w157,w10],[w18,w0,w118,w1,w3,w10,w169],[w168,w18,w0,w118,w1,w3,w10],[w53,w0,w1,w2,w19,w10,w127],[w53,w0,w118,w1,w2,w3,w10],[w0,w222,w1,w2,w19,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 138 [11686276813574185695,5481689652831825983,18050988138487022303,2512887843165997812,13992108566332858186,15072982953607635679,17430146815154597364,8227506985839030829,17620479409016417786,3687872235044803373,3687884255255605983,16112652361068938943,3311609034396529682,18388442738096934690,3312998819266794029,17780824834170871713,17762528943014310701,18076079872373727533,16105767229906080301,10605405629564545554,9489034996944658349,229119681308013279,9886209749097757503,16074242040352804638,3312154731299405360,879010837954092467]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w40,w0,w118,w1,w2,w19,w10],[w40,w0,w118,w2,w19,w10],[w40,w0,w1,w2,w164,w19,w10],[w0,w118,w1,w306,w2,w3,w10],[w223,w0,w118,w1,w2,w3,w10],[w40,w0,w118,w1,w2,w157,w10],[w0,w118,w307,w2,w3,w10],[w224,w0,w1,w2,w225,w10,w127],[w224,w0,w1,w2,w19,w10,w127],[w224,w0,w118,w1,w2,w3,w10],[w224,w0,w118,w2,w3,w10],[w226,w0,w1,w2,w19,w10,w127],[w226,w0,w1,w2,w10,w127],[w167,w92,w0,w1,w2,w19,w127],[w92,w0,w118,w1,w2,w19,w10],[w92,w0,w118,w2,w19,w10],[w102,w92,w0,w1,w2,w19,w127],[w92,w0,w1,w2,w164,w19,w10],[w0,w131,w1,w2,w3,w127],[w167,w92,w0,w118,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 157 [4957508483700339483,11176557494072881947,1991931537301122843,12718411416106320308,13383909603353899449,9179248419513524913,8879800196703522620,17932756670134235871,16370013692726604589,17312645532572651229,12916082036061691699,16083466162810242999,17101344207793288258,16087779546937105907,873121371319762738,3311329506684171405,3311347558109144180,2026044393743638292,9524537675756096068,13969948628019850740,13969924348905270770,12983297204002168899,14136227550106351631,16085516207854485727,1680733633]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w0,w118,w1,w308,w2,w3,w10],[w227,w0,w118,w1,w2,w3,w10],[w92,w0,w118,w1,w2,w157,w10],[w168,w92,w0,w118,w1,w2,w3],[w0,w232,w1,w2,w19,w10,w127],[w0,w232,w2,w19,w10,w127],[w309,w0,w2,w19,w10,w127],[w0,w118,w1,w2,w19,w10,w310],[w0,w118,w2,w19,w10,w310],[w0,w1,w233,w19,w10,w127],[w234,w0,w1,w19,w10,w127],[w0,w1,w2,w236,w19,w10,w127],[w0,w1,w2,w164,w19,w10,w310],[w0,w1,w2,w19,w10,w311],[w0,w232,w1,w2,w238,w10,w127],[w0,w231,w232,w1,w2,w3,w10],[w0,w231,w1,w2,w3,w10],[w0,w232,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w157,w10,w310],[w0,w231,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 210 [4818726109967497398,2160956922562535223,3313664012535592044,17566154204546981876,4401474727170278701,16086054323296981991,17420153984786879314,17524649073028449581,16093628606667034432,17557869384470114386,4946265922091308333,16114097723536838132,3313024949028890450,1966193832768441477,12345175410258141092,5971622841023179322,6583114677384773301,3312253196755030751,3311223085694139749,16085931178094706133,14208279877873471058,954327599205405407,4410481935274663708,16020112136082296125,17921861365391218611,3310908554442104577,7124415266349263653,16112759261728459200,14030334300172960594,5971558210840212153,3310817388724104689,13934945648207994678,503282054601]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w235,w0,w118,w1,w2,w3,w10],[w235,w0,w1,w2,w3,w10],[w0,w118,w1,w233,w3,w10],[w234,w0,w118,w1,w3,w10],[w17,w0,w118,w1,w2,w19,w10],[w17,w0,w118,w2,w19,w10],[w17,w0,w1,w2,w164,w19,w10],[w17,w0,w118,w1,w2,w157,w10],[w240,w0,w1,w2,w312,w10,w127],[w240,w0,w1,w2,w3,w96,w127],[w240,w0,w1,w2,w19,w10,w127],[w240,w0,w118,w1,w2,w3,w10],[w0,w1,w241,w19,w10,w127],[w0,w118,w1,w241,w3,w10],[w242,w0,w1,w19,w10,w127],[w242,w0,w118,w1,w3,w10],[w243,w0,w1,w2,w19,w10,w127],[w114,w0,w1,w2,w19,w96,w127],[w114,w0,w118,w1,w2,w19,w10],[w114,w0,w118,w2,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 190 [16112809310009471795,16112021756679145554,1005801210660123234,4674529765042085700,3313465988280005812,11902444020399316022,14589426361233611932,872365838326350912,16102635812142901818,8095144054969116800,12998197116026629621,4419770625159445340,8515732210812609247,16097796757257595965,7124585029475879010,3312245087823055302,3314296083523300246,7124581800704011190,7209692781540019708,6215213106595521247,18141026326666896095,7124490298707994157,3314610576005934581,4922261628785411302,1101801769908200159,15861102449178894149,4901937296411238884,68627956]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w114,w0,w1,w2,w19,w170,w127],[w114,w0,w1,w2,w164,w19,w10],[w114,w0,w118,w1,w2,w3,w96],[w0,w118,w1,w313,w2,w3,w10],[w244,w0,w118,w1,w2,w3,w10],[w114,w0,w118,w1,w2,w157,w10],[w114,w0,w118,w1,w2,w3,w169],[w0,w1,w245,w2,w3,w10],[w246,w0,w1,w2,w19,w10,w127],[w246,w0,w118,w1,w2,w3,w10],[w0,w36,w118,w1,w2,w19,w10],[w0,w36,w118,w2,w19,w10],[w0,w36,w1,w19,w10,w57,w127],[w0,w36,w1,w2,w164,w19,w10],[w0,w36,w118,w1,w2,w157,w10],[w0,w36,w118,w1,w3,w10,w57],[w63,w36,w1,w3,w10,w127],[w0,w1,w2,w314,w10,w127],[w247,w0,w1,w2,w19,w10,w127],[w247,w0,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 141 [8277612731175682783,18166952873956879857,3314016908449426932,16138136851694076902,16087370102976936034,13164148013664173634,1004991971462200422,11466410482858008488,3976104192818252725,5567419867728733215,12804704470360503244,1016485971921673713,18213041843240748109,16076521557483309069,1967306874912953714,8587791037695217051,13457019254611407583,17446675576269775392,2262827849590003501,12347527929757633314,5825225573365653051,7334177054604602869,8859126]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w0,w118,w2,w71,w19,w10],[w0,w188,w118,w1,w71,w3,w10],[w249,w0,w1,w2,w19,w10,w127],[w249,w0,w118,w1,w2,w3,w10],[w41,w0,w118,w1,w2,w19,w10],[w41,w0,w118,w2,w19,w10],[w41,w0,w1,w2,w164,w19,w10],[w41,w179,w0,w118,w1,w3,w10],[w41,w0,w118,w1,w2,w157,w10],[w250,w0,w1,w2,w19,w10,w127],[w250,w0,w118,w1,w2,w3,w10],[w0,w1,w2,w19,w72,w127],[w0,w118,w1,w2,w3,w72],[w0,w1,w251,w2,w19,w127],[w0,w118,w1,w251,w2,w3],[w22,w0,w118,w2,w19,w10],[w100,w0,w1,w2,w19,w172,w127],[w0,w1,w2,w19,w172,w127],[w252,w100,w0,w1,w2,w19,w127],[w252,w0,w1,w2,w19,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 196 [16952574053424515423,1966301393019067332,6679851390979546696,13435046253699953375,8277416333977353201,2182890414598036298,17603678267661110415,11185660404144403616,7838284209901094847,6606532119641644875,15505329137759529933,5470535122490747883,15326660841216668127,6574551593197076284,13744549418831100597,9286197279088962366,13410382138170617343,9345454176312176113,13651218663603810740,14924350540449006001,3311584100796386587,2025601882014212087,13871895049408673807,14016010440129654259,2041599776096764115,9430376301513920213,120294215177941]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w100,w0,w118,w1,w2,w19,w10],[w100,w0,w118,w2,w19,w10],[w100,w0,w1,w2,w164,w19,w10],[w0,w118,w2,w19,w253,w10],[w141,w0,w1,w2,w253,w10,w127],[w254,w0,w1,w19,w10,w127],[w255,w0,w1,w2,w19,w127],[w214,w0,w118,w2,w19,w10],[w0,w1,w256,w19,w10,w127],[w257,w0,w1,w19,w10,w127],[w258,w0,w118,w1,w2,w19,w10],[w258,w0,w118,w2,w19,w10],[w258,w0,w1,w2,w143,w10,w127],[w141,w258,w0,w1,w2,w10,w127],[w258,w0,w1,w2,w164,w19,w10],[w0,w315,w118,w1,w2,w19,w10],[w0,w315,w118,w2,w19,w10],[w0,w315,w1,w2,w164,w19,w10],[w104,w0,w1,w2,w19,w10,w127],[w0,w118,w2,w19,w10,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 249 [5201077589571574747,4907701606301293363,9430270400504572443,3699757620822667457,15826557777582150111,11807145394633367515,8981094598656828190,4734605895545662963,12272577397014408698,13500516446745669114,16653810606804269003,17527362015376306993,3760721923735296786,3722849764408892915,4442851573250112691,14424454921923035871,9430387117008866109,9430515543182278333,16116181834292506303,15819380405975625090,3310632034575010331,17523123127772363496,11642613217224691488,17407221091829413306,8019798984394524717,14455229087656592433,4834316710218313280,14780237589538161476,14493392691614880479,16403133019518807536,5834891952509370803,199752]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w173,w0,w1,w2,w19,w10,w127],[w167,w0,w118,w1,w2,w19,w10],[w167,w0,w118,w2,w19,w10],[w167,w79,w0,w1,w2,w19,w127],[w167,w0,w1,w2,w164,w19,w10],[w0,w1,w259,w19,w10,w127],[w0,w260,w1,w19,w10,w127],[w97,w0,w118,w2,w19,w10],[w215,w0,w118,w1,w2,w19,w10],[w270,w0,w118,w1,w2,w19,w10],[w0,w188,w118,w1,w2,w19,w10],[w0,w316,w118,w1,w2,w19,w10],[w168,w0,w118,w1,w2,w19,w10],[w0,w118,w1,w101,w2,w19,w10],[w141,w0,w118,w1,w2,w19,w10],[w0,w118,w1,w88,w2,w19,w10],[w0,w118,w1,w2,w19,w10,w57],[w74,w0,w118,w1,w2,w19,w10],[w79,w0,w118,w1,w2,w19,w10],[w0,w118,w1,w2,w317,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 183 [5499163671441363423,9921645014682307635,5833094937347113396,14286226855622070751,3695535481324618944,2040624070672965613,6426059645303838037,4231894203207202099,11883661030574972907,17601291297577252004,11863688357202127149,15223087241649917428,17525919438420703705,15823729313479087373,5484043787335503674,14066087265976807244,9922586334487753148,5373602723263724571,4111712557058462431,4961046976633533151,17596761923043148211,4715067796608575789,18538302619]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w102,w0,w118,w1,w2,w19,w10],[w215,w0,w118,w2,w19,w10],[w0,w118,w265,w2,w19,w10],[w216,w0,w118,w2,w19,w10],[w270,w0,w118,w2,w19,w10],[w0,w188,w118,w2,w19,w10],[w0,w118,w2,w144,w19,w10],[w179,w0,w118,w2,w19,w10],[w0,w316,w118,w2,w19,w10],[w0,w118,w2,w19,w10,w169],[w168,w0,w118,w2,w19,w10],[w318,w0,w118,w2,w19,w10],[w0,w118,w101,w2,w19,w10],[w0,w118,w2,w19,w143,w10],[w141,w0,w118,w2,w19,w10],[w0,w118,w88,w2,w19,w10],[w0,w118,w2,w19,w10,w57],[w74,w0,w118,w2,w19,w10],[w79,w0,w118,w2,w19,w10],[w0,w118,w2,w317,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 536 [4736275955742972684,3311444927840121268,3039350037996833802,17501515519088012788,12298685516365427245,2248601195371511459,17628313994810507764,3311456595687991853,12311491774428916346,4831317536230032411,16357968797029579427,13423276975323819681,11865381645535817201,11736286268289098666,13592672510927642875,3310632409787674097,12737390639455093760,4945230299736379201,16090058666940428723,14130963336390790818,2182024022830891483,1953230704698571291,805564623118605128,13415646163067214619,4885353645211836187,14169532422871593396,8004851350532533824,3665734512260867121,11791183445377282241,3693431198622892851,16116707620093759387,15551142493250929586,3310764611008852791,16072295062075870340,16088057755226813618,4976344216075781554,3521608519497958555,18022055797366918645,12804299847823489837,12807253139025246281,4736431402668278849,10583235674112570079,3592680882296270320,4486062299650737140,4918415245177970506,16102670995620488219,4918850267669283218,14721056478714770602,12889103324938604767,15793547801729646156,18425034535602957812,5264439966418917933,12889034050067777807,4914625398589644360,1964767579247588379,16126336607514280372,1099804416741062288,11836237034875208777,3333986296113382564,11189831722242130655,4667387489807693836,71586036]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w0,w118,w2,w19,w10,w170],[w102,w0,w118,w2,w19,w10],[w277,w0,w1,w2,w19,w10,w127],[w0,w1,w101,w19,w10,w57,w127],[w0,w1,w101,w2,w164,w19,w10],[w278,w0,w1,w2,w19,w10,w127],[w279,w0,w1,w2,w19,w10,w127],[w141,w0,w1,w2,w164,w19,w10],[w262,w0,w1,w2,w19,w10,w127],[w281,w0,w1,w2,w19,w10,w127],[w0,w1,w88,w2,w164,w19,w10],[w63,w0,w1,w2,w19,w10,w127],[w63,w1,w2,w19,w10,w127],[w263,w1,w2,w19,w10,w127],[w0,w206,w1,w2,w19,w10,w127],[w0,w206,w2,w19,w10,w127],[w76,w0,w2,w19,w10,w127],[w0,w1,w2,w282,w19,w10,w127],[w0,w1,w2,w164,w19,w10,w57],[w74,w0,w1,w2,w164,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 185 [16072408306969666015,2251300885792420210,14142486252147655091,9921647419863993392,2158648313509069236,906399979528183678,3694010382612122700,3311754049091253620,12806182212210974587,6614551099415254460,16116463296318221813,2259553767048039602,14042046753590343007,15372806383572102649,3310950099924639694,3266613599206714859,8443495980210261333,4466213980868894583,17911095903947775805,16077267174769416493,3310940505781632450,3751308804436078060,6003532542010933491,2030551364667651411,14712692372082246367,19136097735683572]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w0,w264,w1,w2,w19,w10,w127],[w0,w1,w283,w2,w19,w10,w127],[w102,w79,w0,w1,w2,w19,w127],[w79,w0,w1,w2,w164,w19,w10],[w0,w1,w2,w317,w164,w19,w10],[w177,w0,w1,w2,w19,w10,w127],[w178,w0,w1,w2,w19,w10,w127],[w102,w0,w1,w2,w164,w19,w10],[w319,w0,w1,w2,w164,w19,w10],[w320,w0,w1,w2,w164,w19,w10],[w0,w1,w321,w2,w164,w19,w10],[w322,w0,w1,w2,w164,w19,w10],[w0,w1,w2,w323,w164,w19,w10],[w324,w0,w1,w2,w164,w19,w10],[w0,w315,w118,w1,w2,w157,w10],[w0,w315,w118,w1,w2,w3,w169],[w0,w1,w2,w325,w10,w127],[w104,w0,w118,w1,w2,w3,w10],[w0,w316,w118,w1,w2,w3,w96],[w173,w0,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 59 [14041990739220684781,5489317169831105603,18001105151365881333,3255537045847608621,4966147795379802847,12954591463010499916,1025445145761400502,2158288803923549980,15195031952954679230,257514273791950276]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w167,w0,w118,w1,w2,w157,w10],[w167,w318,w0,w118,w1,w2,w3],[w167,w79,w0,w118,w1,w2,w3],[w0,w118,w1,w259,w3,w10],[w0,w260,w118,w1,w3,w10],[w216,w215,w118,w1,w2,w3,w10],[w215,w0,w118,w1,w2,w291,w10],[w215,w0,w118,w1,w2,w3,w174],[w0,w118,w1,w2,w3,w174],[w187,w215,w0,w118,w1,w2,w3],[w187,w0,w118,w1,w2,w3],[w215,w118,w1,w265,w2,w3,w10],[w215,w0,w118,w1,w2,w157,w10],[w0,w188,w1,w265,w2,w3,w10],[w179,w0,w1,w265,w2,w3,w10],[w0,w118,w1,w266,w3,w10],[w267,w0,w118,w1,w3,w10],[w0,w118,w1,w268,w2,w3],[w269,w0,w118,w1,w2,w3],[w216,w270,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 152 [15194948527479656347,14827586526100250421,15389608811815723837,17560436105960207930,15268625473479600429,16130624126725578627,733513053721457792,16085798640609583583,4357564634912508114,16116428069786460895,14279619374854100946,15605781320673656269,3310180280961740278,15195018896376189869,14034965101705821625,11736270904134678934,13575586970386250181,12942336174852355004,14079997801905545442,17488240841976327673,14457363615779397377,1043496577457977]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w0,w261,w118,w1,w3,w10],[w270,w0,w188,w1,w2,w3,w10],[w179,w270,w0,w1,w2,w3,w10],[w270,w0,w118,w1,w2,w157,w10],[w271,w0,w118,w1,w2,w3,w10],[w0,w188,w118,w1,w2,w157,w10],[w0,w188,w118,w1,w3,w10,w57],[w272,w0,w118,w1,w2,w3,w10],[w273,w0,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w3,w134],[w0,w118,w1,w274,w2,w3],[w326,w0,w118,w1,w2,w157,w10],[w327,w0,w118,w1,w2,w157,w10],[w140,w0,w118,w1,w2,w157,w10],[w0,w316,w118,w1,w2,w157,w10],[w168,w0,w118,w1,w2,w157,w10],[w0,w118,w1,w328,w2,w157,w10],[w329,w0,w118,w1,w2,w157,w10],[w0,w118,w1,w88,w2,w157,w10],[w0,w118,w1,w2,w157,w10,w57]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 106 [18145811698115374124,17988185967484395476,11736216401716531156,12518831447868308923,1967314142980519622,3314318232819454687,7375915093509229530,13808844922506093279,4598983685287456244,18266383978196589667,3691146619505281837,4575902529237254367,15789107856229244315,13420214460822313883,14199705884434922494,3311358185481492912,18979967117483854]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w74,w0,w118,w1,w2,w157,w10],[w79,w0,w118,w1,w2,w157,w10],[w0,w118,w1,w2,w330,w157,w10],[w331,w0,w118,w1,w2,w157,w10],[w0,w316,w118,w1,w2,w3,w169],[w175,w0,w118,w1,w2,w3,w10],[w176,w0,w118,w1,w2,w3,w10],[w168,w318,w0,w118,w1,w2,w3],[w168,w79,w0,w118,w1,w2,w3],[w0,w118,w1,w275,w3,w10],[w0,w276,w118,w1,w3,w10],[w0,w118,w1,w2,w332,w3,w10],[w280,w0,w118,w1,w2,w3,w10],[w262,w0,w118,w1,w2,w3,w10],[w63,w0,w118,w1,w2,w3,w10],[w63,w118,w1,w2,w3,w10],[w263,w118,w1,w2,w3,w10],[w119,w0,w118,w1,w2,w3,w10],[w119,w0,w1,w2,w3,w10],[w0,w206,w118,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 143 [1004522454750370628,14428162073083174809,2242215039560785395,16348027606873125599,14279615571742940216,12481975816327425485,5430547261250974431,7723105535648807318,13487710089586118879,14547435193694550237,15793550370087338930,16096498104223326943,16078398361355082978,16094856630887214546,16946476793833940594,18333920326842756525,11297611691025686502,15194946585500824287,14903219757790749502,8587790941111312229,7333613711516478774,932779187595]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w0,w118,w1,w333,w2,w3,w10],[w0,w264,w118,w1,w2,w3,w10],[w192,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w193,w10,w127],[w63,w1,w299,w2,w3,w10,w127],[w192,w63,w1,w2,w3,w10,w127],[w63,w1,w2,w193,w10,w127],[w0,w206,w1,w2,w301,w10,w127],[w0,w145,w206,w1,w2,w3,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 521) (nx := stop_x_5) (decHints stop_P 86 [13254426386678797878,7740510129780612987,4268234868467240763,18157617530682543923,16348062013319876524,1004497315902124554,12753324490879016921,18427571751947742704,1079734696749555245,16112804122075107551,3312556817561550562,1139691973411659726,13587606130392747965,3313462631347400183,59104013822]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5))) ++ ((stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)) ++ ((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ stop_d_6_12)))) ++ (((stop_d_6_13 ++ (stop_d_6_14 ++ stop_d_6_15)) ++ ((stop_d_6_16 ++ stop_d_6_17) ++ (stop_d_6_18 ++ stop_d_6_19))) ++ ((stop_d_6_20 ++ (stop_d_6_21 ++ stop_d_6_22)) ++ ((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)))))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5))) (LevelN_append (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)) (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 stop_l_6_12)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_13 (LevelN_append stop_l_6_14 stop_l_6_15)) (LevelN_append (LevelN_append stop_l_6_16 stop_l_6_17) (LevelN_append stop_l_6_18 stop_l_6_19))) (LevelN_append (LevelN_append stop_l_6_20 (LevelN_append stop_l_6_21 stop_l_6_22)) (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26)))))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 529 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w24,w23,w1,w2,w3,w10,w127],[w23,w0,w1,w2,w194,w10,w127],[w23,w0,w1,w2,w3,w10,w138,w127],[w23,w0,w1,w2,w3,w138,w127],[w0,w1,w2,w3,w138,w127],[w196,w23,w0,w1,w2,w3,w127],[w196,w0,w1,w2,w3,w127],[w23,w1,w302,w2,w3,w10,w127],[w23,w54,w0,w1,w3,w10,w127],[w18,w23,w0,w1,w3,w10,w127],[w23,w0,w1,w2,w19,w10,w127],[w23,w0,w1,w2,w3,w10,w96,w127],[w167,w23,w0,w1,w2,w3,w10,w127],[w23,w0,w118,w1,w2,w3,w10],[w0,w36,w1,w302,w2,w3,w10,w127],[w41,w0,w1,w302,w2,w3,w10,w127],[w0,w1,w302,w2,w19,w10,w127],[w0,w118,w1,w302,w2,w3,w10],[w0,w1,w200,w3,w10,w127],[w201,w0,w1,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 594 [18103063256984746752,4265952343705575182,18094473154418931486,13569096070876690191,13670314617018741229,12699149284279287219,12686569485726183424,1098028940384392656,16411117301999584204,4340462248447323905,14108967553450887535,7202892096254049027,13838171530777886960,9291125961199205379,859128153464713020,13101166907995667456,9292562885494486480,4359752479869242123,14105286386257751100,18229202378145378307,15483312670044548603,7862739248139324870,2409391088213614383,15483312658554158110,14259079688832685302,2661754854520638927,5827610698680825659,16172426516287914941,8555906907939957521,17323954396269556495,7760250551307198514,30118282069730992,12765086671189275951,16102263882301467398,17323953292462961568,5056408201584739,1296490751326879851,8023012495341614899,12983700906432458969,4044042212076271757,13127952858681034611,53549771900648893,16139544314917817840,12685363581347133088,7255548282695169987,15842967488416416950,2259930658353670584,12948613293851889518,12825615937817604787,7133060931309075231,2256087306481949659,17815109392536636194,8320886355665232133,3708502428634805054,6870059534496510351,8600456332878263729,11207082874775432988,4479739310953132855,8949633410725442591,3393727504200973099,17738379924907895601,6873258372841884453,12817559026547090099,8609404155999150107,2165071567305806304,423918910252646887,8606765331312140830,4304804335113196000,8055058912]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w0,w1,w202,w2,w3,w127],[w203,w0,w1,w2,w3,w127],[w24,w0,w1,w2,w3,w10,w304,w127],[w24,w0,w1,w303,w2,w3,w10],[w24,w27,w1,w2,w3,w10,w127],[w24,w54,w0,w1,w3,w10,w127],[w18,w24,w0,w1,w3,w10,w127],[w24,w0,w1,w2,w19,w10,w127],[w167,w24,w0,w1,w2,w3,w10,w127],[w24,w0,w118,w1,w2,w3,w10],[w0,w1,w205,w3,w10,w127],[w0,w34,w1,w3,w10,w127],[w27,w0,w36,w1,w2,w3,w10,w127],[w27,w0,w1,w2,w71,w3,w10,w127],[w41,w27,w0,w1,w2,w3,w10,w127],[w22,w27,w0,w1,w2,w3,w10,w127],[w27,w0,w1,w2,w19,w10,w127],[w27,w0,w118,w1,w2,w3,w10],[w0,w1,w146,w2,w3,w10,w127],[w122,w0,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 541 [8607979188929990624,13691993853450739645,15407009281855092194,4106112394180653237,15038054874526904351,11591984722300227765,8970092025713740030,3107058211417176971,12948608363510609039,266618134116874191,16157512158533386831,2788074770852548082,2165306421359412913,18419968126837615467,16171022076829497869,12831305435511195314,8912623861930307878,12747094283289410411,17323990997869199606,6590977583704569798,17667856063362980693,3995792326220546880,3585366070330325039,4542732599149429747,17379175299821538815,14395839111609658130,4275320601172100743,8970121473418799915,85009276291498803,8599895556970384304,15842480167881350663,2193781050967072299,1144439879344460256,7708225254639335280,1162243172359602665,1007608994315951890,15258108846565750587,148419836190378993,17376922618425180449,616801788277644045,10352433118195872271,13210622687327254393,9752294707034552565,10338843588946262488,18003656622826125177,3160272992884989285,17632356053031799771,13270748585694247018,1021039425828367209,6854744781731277627,5736927272168585688,2315905407622175190,4265782061989334800,8868048301024936953,556110146784064435,10058983348680788747,1814687943863376267,13254954831312812846,10379401893980496095,3394376149746944907,17984554881437593881,7510872928786888]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w0,w1,w2,w3,w69,w127],[w166,w0,w1,w2,w3,w127],[w18,w54,w0,w1,w3,w10,w127],[w18,w54,w1,w3,w10,w127],[w54,w0,w1,w71,w3,w10,w127],[w41,w54,w0,w1,w3,w10,w127],[w54,w0,w1,w2,w19,w10,w127],[w54,w0,w118,w1,w2,w3,w10],[w54,w0,w1,w3,w10,w57,w127],[w54,w0,w1,w146,w3,w10,w127],[w122,w54,w0,w1,w3,w10,w127],[w54,w0,w1,w154,w10,w127],[w54,w0,w1,w3,w10,w69,w127],[w54,w0,w1,w3,w69,w127],[w166,w54,w0,w1,w3,w127],[w54,w92,w1,w3,w10,w127],[w114,w54,w1,w3,w10,w127],[w54,w0,w1,w19,w10,w127],[w54,w0,w1,w3,w10,w96,w127],[w167,w54,w0,w1,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 993 [770668529980518651,651086946918664799,18342889680121950689,11439337386841975560,12363191346748365743,17048846545263241995,76843862106806539,18064467374219846046,13804851908029890378,6857200588613033631,2165301246758457131,13326586664299932706,12761441038497461233,7786724990241545147,211672414097422017,17307269529403310816,153128856015957108,17307055123626802720,17435334259687567123,144643155556310636,484469090185843218,13333463876479558146,14465441065975131180,1255097063460056098,917804287725204171,1270844234801094690,1286043848873664315,6609974889162780450,7714089048466978227,15399449737327237979,13284470964891674864,6150531662413658549,4596991439768944475,13789841307925346748,12809840013117496821,17633397606918609797,284769889823968012,13279791252781353803,7617921558061644212,13816872909201693771,14035016060775124834,3239424454767211698,13564643220396133275,5441678452306208249,3322160158707331455,3315352063471321344,5328360475124744607,792944475869254015,10309351065078251410,13343634902856179227,11462088717104185574,18210745377208920822,4393717974219855133,11408144525163547595,15274288181157011679,3527672879215476769,796218765610578703,4547297626108497931,13398509367249015069,17469295788918117759,11058581587731013387,2067456240406609681,7767525693074414478,11225775587124538315,13316924160638425992,11227738512911471866,18064143412230654543,115836417338809296,17296373504863746545,16152143229841694855,12461472311052065266,12324955774505650955,49558523766422704,3182931320719870731,6779464650148745483,7712045385639341584,484558101621241520,15500824561418154091,796001467356012459,12325132953248046799,12952240015654683103,76578648681920912,789398632353631201,9808269457753539039,11241448416129513,17930719624800368304,12682286015685553004,5114074794229676246,5732243875515914125,16180721901528803547,17346987014824659154,538120745108048772,9210072140999596016,14988063054178527223,16645311919862668287,11482977369424076289,4030882054987838902,11482816883494870875,6594871495495507197,8327682893270036379,17806235047283691999,16076741037456399271,10511290601630987665,2021724293454231991,16112503604526027231,12693879888536963985,5472401360361160928,6421555690960974000,18271630354323344959,12685248442571410423,12884693942763647152,3314942942874092224,1084183340084228107,12685456848343216371,3952756984562368,12715621704299206384,210281483333632]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w54,w0,w118,w1,w3,w10],[w0,w217,w1,w2,w3,w10,w127],[w334,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w21,w19,w10,w127],[w0,w118,w1,w2,w21,w3,w10],[w0,w1,w56,w2,w3,w10,w127],[w0,w26,w1,w2,w3,w10,w127],[w18,w0,w36,w1,w3,w10,w127],[w18,w22,w0,w1,w3,w10,w127],[w18,w0,w1,w2,w19,w10,w127],[w18,w0,w118,w1,w2,w3,w10],[w18,w0,w1,w56,w3,w10,w127],[w18,w0,w26,w1,w3,w10,w127],[w18,w0,w1,w139,w3,w10],[w18,w0,w1,w19,w10,w127],[w18,w0,w1,w3,w10,w96,w127],[w167,w18,w0,w1,w3,w10,w127],[w18,w0,w118,w1,w3,w10],[w0,w1,w20,w2,w3,w10,w127],[w53,w0,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 880 [729007756017792847,12713514364949356363,9564044288086465780,16081030444448959387,12943872180522711169,11212699408202937586,16340676890567439032,3142256573923957632,17994180045927981535,9924166190548875549,3168596787743107995,2455552581449779640,556114783812695985,2157835381275762462,299881228793722,7417956882146071073,16141165012701842235,6175936419433230881,15682061080569815519,18137608946006498803,16093705433662208541,17984645065065356449,11306882789646755425,11284364748904767967,7498764313789374943,6845754265707636892,11664106646421578283,1153485615193535423,13995815462013451131,10032765431041702670,18157107427164974987,12800056974286925711,14663492732229197303,2241418156747241402,16324576180785865206,4259836536677180145,16080318737758203052,16301662519868665184,13806894868650700818,10478768102945042713,1236637349195395551,133715977608769313,2385695711123609265,1641211388705092063,12817152778022424465,17681028642124903833,16092299711479753501,16118652832050993841,2158760324982243248,2160526848186864987,12752804134885461947,1093905634050290143,7117570869058033755,7058935851752562166,17899076361087837727,13182588566425208336,2159020556675738722,7399940926648475436,16073623811464568310,7528882236243901617,17459362781210210846,7736091214161792029,16117376042324201486,10127502587986626497,13969919765237247163,70863382856720169,17438209090810986511,2471383222015881976,2789610992830393026,17555277280742079410,13969886908738415674,7812773853026711757,12397598312285462412,10084167328550822572,1090553005234839330,7751810659128143403,16322937581987654508,10093113359321659585,17920089900522207372,6784867388295865008,16099275709453958239,17657802698296088513,1117707776919158045,8032204214052261723,8464183307374026620,2158647794737599772,11321481081612525437,5830771222255631119,16118653327679148511,1105733831471173073,2158315203872301099,16068849861381906301,16121582349313769169,1081134209241514176,16149386918185260736,15249433778711813043,7812721733323699669,17294422911580553439,16068945741160090909,2266700795435941841,17734645303050461903,7548560117241687581,16077402485840531935,13695212606366856161,3127768575866783218,6781841662779246123,2159161420893094159,17370275039715231358,17730944484605144349,7498766538718047517,2168830061167252448,12686521067510658939,17848857267324816280,10511537300493629265,10240606179001207691,161357303]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w40,w0,w1,w2,w19,w10,w127],[w40,w0,w118,w1,w2,w3,w10],[w0,w1,w307,w2,w3,w10,w127],[w224,w0,w1,w2,w3,w10,w127],[w92,w0,w1,w2,w19,w10,w127],[w167,w92,w0,w1,w2,w3,w127],[w92,w0,w118,w1,w2,w3,w10],[w0,w1,w2,w19,w10,w310,w127],[w0,w232,w1,w2,w3,w10,w127],[w309,w0,w1,w2,w3,w10,w127],[w0,w118,w1,w2,w3,w10,w310],[w0,w1,w233,w3,w10,w127],[w234,w0,w1,w3,w10,w127],[w0,w1,w2,w3,w10,w311],[w17,w0,w1,w2,w19,w10,w127],[w17,w0,w118,w1,w2,w3,w10],[w0,w1,w335,w2,w3,w10,w127],[w240,w0,w1,w2,w3,w10,w127],[w0,w1,w241,w3,w10,w127],[w242,w0,w1,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 750 [14653462071907408725,12809836158824700875,6149478093778606933,16991551424026500983,2158550708165664747,17632635702306884590,9563895375745228317,11053630870515921590,16112962602778292703,14393285976640737,12822275131845095483,13897892085469680563,12683176553307911093,17922272322930016499,12763786147990990950,18122257246052097527,10055187706981088051,3743601655927407423,17722191422925430528,4548060807171358515,8006825461191488485,14321692385520120287,16093460803332894545,2159125138050513137,2158750403624230831,1005828899121258431,17204279300416662636,4251433486021037552,16068939067840577759,1008509309275732209,207007192507922044,17428761366779639392,1005347810865782260,7732507620815693484,17366688912149734070,18010421714134416397,16121776137530489869,6157959452606557120,3312169024841897845,6930464794280687424,12808470247040540477,15637306551320096629,12695070619741319616,9767184849691941949,207019425685964699,13901494635424059261,17306765874004164611,8287432269498137995,1359805675964990175,8868187235255503824,1047996651624495991,3312170889112457019,13118470297969784656,16093628616488740450,3107815738317586706,3112319337893921503,207056044784095967,3098808539062847943,1359853214339185451,3142493489971219301,2166759371761812152,8586947708025962939,13695984476683312647,2377913466143797728,3312254452485972062,14272716172436141968,18303164476844399563,207014998577056522,3313470653239162748,137286933137072112,26189667078508224,2021365395128516615,2031616931023663555,8599470716955921783,16126279720531594524,15117670116609619986,6976582426530229744,13097230514224543174,16336908990266369202,9286272958021184353,17708925320857464311,16105204310339449133,4026319410314476992,13220229991086927879,4290524101048212999,8868187166525590411,556114783812391647,13309615601057796831,563281953861930488,4674702525650965215,13694232614920024101,2163830023716827618,3160363439292080061,16149470521726197790,8637341203554840081,2512887510358631135,527896340864658]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w114,w0,w1,w2,w19,w10,w127],[w114,w0,w1,w2,w3,w96,w127],[w114,w0,w118,w1,w2,w3,w10],[w246,w0,w1,w2,w3,w10,w127],[w0,w36,w1,w71,w3,w10,w127],[w0,w36,w1,w2,w19,w10,w127],[w0,w36,w118,w1,w2,w3,w10],[w0,w36,w1,w3,w10,w57,w127],[w247,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w71,w19,w10,w127],[w0,w118,w1,w2,w71,w3,w10],[w249,w0,w1,w2,w3,w10,w127],[w41,w0,w1,w2,w19,w10,w127],[w41,w0,w118,w1,w2,w3,w10],[w250,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w3,w72,w127],[w0,w1,w251,w2,w3,w127],[w22,w0,w1,w2,w19,w10,w127],[w22,w0,w118,w1,w2,w3,w10],[w100,w0,w1,w2,w19,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 816 [3311647457908438389,3311611453197604337,16548465233648506162,5921658749649909105,3311645270296682301,3310145990294369650,1004548036824662209,17591868414484226120,2470239759295774848,3126765740535904271,7185126165997301238,7376934532524413663,17738384285666255583,2513006381820405339,11264116156118464972,7391020489323717343,13164322014951991750,794808090241997755,2512902699263561739,795754708923580350,17009531892884905881,2243037896247358175,2387241765191766513,12867825583782959663,5718430431114370595,16552230227915012863,6594876632024274128,3311652858959844331,6574902178574494483,5470540037046350559,7718594393270312747,5441672945267870539,6659056157573184015,17668429802987165259,11597106450079824800,3665731147904725727,17508623981595268278,10457642975677805357,3311185912079266527,1161401703073524067,4322183585203317505,18088628441132315359,10127341620216082114,12836300939525307195,10133994141654376239,3987254870700192396,3665704825331758421,8888794725339190075,12913398503673115365,13144374397414398963,4265918846313822610,12516398344704407142,5103823636301411,12948895325029996209,18126016031723889159,11741601712474339503,14018829526718296799,6150612189181334058,12631849485941580021,17522927664540505436,6182691136453402445,16370010886797083359,5577820612496767158,6847144781240756335,3310782203387323381,5616883698292378932,1253774641731748575,8870890284365447712,10056550109920476987,12948248124756048267,18428975159122210579,9868428844524459053,9212107202991354337,16221577458271369917,17744991600510083825,16110414571348405207,12325133486919685954,52085625328418175,18064467649097752926,12391669734634944525,16221571420333768927,8483000054093798913,6320157442491735899,6585439067523349339,13382546741349184859,16094625866675303861,3844590521910933681,6572368957595115499,6065773321511678955,17891476848466337611,13205362644898827075,11177358926731502772,17540630267181222809,13669325661054099267,3311684335158654903,15289141138798087604,16083440075121372661,16102465674309137297,16130727305650487106,897362]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w0,w1,w2,w19,w253,w10,w127],[w214,w0,w1,w2,w19,w10,w127],[w258,w0,w1,w2,w19,w10,w127],[w0,w315,w1,w2,w19,w10,w127],[w0,w1,w2,w19,w10,w96,w127],[w167,w0,w1,w2,w19,w10,w127],[w97,w0,w1,w2,w19,w10,w127],[w0,w118,w1,w2,w19,w10],[w0,w118,w2,w19,w10],[w0,w1,w101,w2,w19,w10,w127],[w0,w1,w2,w19,w143,w10,w127],[w141,w0,w1,w2,w19,w10,w127],[w0,w1,w88,w2,w19,w10,w127],[w0,w1,w2,w19,w10,w57,w127],[w74,w0,w1,w2,w19,w10,w127],[w79,w0,w1,w2,w19,w10,w127],[w0,w1,w2,w317,w19,w10,w127],[w0,w1,w2,w19,w10,w170,w127],[w102,w0,w1,w2,w19,w10,w127],[w0,w1,w2,w164,w19,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 871 [8967642619340594803,12921635691859992371,5971620666073472885,6633227701291435828,10267986515030121591,13066551619292208007,9923739019333425013,15122886466717253427,7290750791264204598,6294866227579285987,13224026414209520351,3347152918956940381,15731882316264241011,13964627665339939289,16268440520430530033,6108221284704961872,6148536012562585685,9042653204610699999,6421561118084256597,7124485900605051359,6148350154979111793,3844760935023697715,9164320304766072755,3312240107051516814,9042398312755057974,2159073459618466867,6300385180518571917,14223176091877373235,7124469649473852612,3311646787597980871,8886582374678484358,1016942648178213349,3698394263803220421,3311081630952219359,3904499915130090422,14120561268804759951,18136523027418419679,3743667750101294365,17726976957779366623,3310402690300735789,16586178988717700054,3665669709790326259,4818837505123213106,16514120295280467760,5056964463073120991,517344834776031967,16079871509587276531,3311679404298335090,9740711015845065575,18118790159988781791,12817150110220804069,373232391192124924,18037725083227804383,16105204281381990173,10447633016014370338,16138418302442435295,3310852570765717634,17690948245964119864,16107174608366430253,3313385847972034946,13095767187727388616,6572921722597219829,4048171673870904235,6174669651706637291,9430350373613582427,17536840941089715646,17101141198977873197,3695254016834360093,3667393914768319797,10583273674537000575,3338774076976757585,17533321865167064408,15092370620898723117,6139907457488006644,6150599632667972319,2823188221242453491,6004809851367251947,17430596697428628191,3311567745227381037,10583273673960846697,16072592662656658936,3311611764128307602,3276419249864892345,960723910129803053,5971090168333767391,13282798713326349653,6149020270128880473,6581365834350179675,18353420686425019829,6175250222041237549,17669059874635289311,6127760774176045357,6903689596413072773,9430305997193634527,3310606280532611801,6132905786593324330,17672070888671393052,6329768056922662701,17678097302517271630,13627322452408089133,5345200061901773852,3683696272921065271,6004905081482784243,4100513043794056531,14241190674115393976,3698963091117553588,14780245056523372620,8031871812908293148,14736586450219692855,16092264280081093828,3023708876516411042,18352696015690895839,3709327811532545309,5971547796975166175,10461293499214929405,1454085724570133215,3486594590242136307,3311053522739880671,16080434467268911018,3314247865910293906,11736164724663819050,15378728270094140]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w0,w315,w1,w2,w3,w96,w127],[w0,w315,w118,w1,w2,w3,w10],[w104,w0,w1,w2,w3,w10,w127],[w0,w118,w1,w2,w3,w10,w96],[w173,w0,w1,w2,w3,w10,w127],[w167,w0,w118,w1,w2,w3,w10],[w167,w79,w0,w1,w2,w3,w127],[w0,w1,w259,w3,w10,w127],[w0,w260,w1,w3,w10,w127],[w97,w0,w118,w1,w2,w3,w10],[w215,w0,w118,w1,w2,w3,w10],[w0,w118,w1,w265,w2,w3,w10],[w216,w0,w118,w1,w2,w3,w10],[w270,w0,w118,w1,w2,w3,w10],[w0,w188,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w144,w3,w10],[w179,w0,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w157,w10],[w0,w316,w118,w1,w2,w3,w10],[w0,w118,w1,w2,w3,w10,w169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 799 [16072361061558301920,16407215647123255760,10043790654068960097,8033691790047857803,11736341993123186280,9071707562921818077,9020256744921584351,4322183585188413622,18088628462339203807,15050901913023284160,12682357681104632578,13852243359258582531,3164907734253121022,16094999881379340075,9163519206756317474,3599996451145644031,3725148552699256668,14439866740213401147,2455271086268103557,10086688808854861745,2157417803015053195,1005255852014297321,3124456963790004061,7379351075946684203,15962715059567421003,2157983665241045068,4565787034371874809,3311769445799556095,5500634524169723723,14245694159229142604,14919874783939179716,3310145773898870793,706883919549620070,9668651979951441662,17924546358605052987,135736414961429293,4322572717762142750,16005195010573648608,1007315075479845803,16149512108308029625,3126261331476060849,3311947123114623478,9669783082876954219,17740766196249537382,7147769386172019655,15182399366441690038,12889166577466464731,16098601597466508729,12889122617557371570,16135040610572885868,3034860380170139826,18095377531165467103,13502600009322593069,12889068881838550525,17590829434467955390,2030543726772452417,16074177736275102515,3183469559966529906,3398956251384603318,16072831726320495489,12876562885578286530,8972496901340906168,3137652101528447100,2159299493718318891,12876697090723536698,1020971083179719730,7058877070760946651,18001653504039760566,13126633271962839942,16336050271273480418,16108300484856576464,15880501104353343938,16081030034784464377,13313448691864222658,5426078112282320372,9562470698395678795,13143227306207463067,14064168146739932660,18190847727441731403,2086501172046925472,7358768727836077558,10045479500658396006,9683774763477685067,3311468115172690646,9562470995110618876,949685321669588031,17420731625040661323,7257993635856882733,4818653028631277791,16083550431387860786,17527534400696434610,18348191866307137413,16073098537002286109,17366688566950965970,11223583773442380077,11183795630906728206,16084274975322857230,12891007696234296626,17526652900203164137,11325982222478179629,18217869446280303327,3110689837958815021,14179104463672894134,11206759550812692068,17858411754352860262,16104280927628623149,15449065455986663282,16094860243269443431,9163519206806650146,7375893241204570111,16085766089052266294,13135707868121910946,101482485893220]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w168,w0,w118,w1,w2,w3,w10],[w318,w0,w118,w1,w2,w3,w10],[w0,w118,w1,w88,w2,w3,w10],[w0,w118,w1,w2,w3,w10,w57],[w74,w0,w118,w1,w2,w3,w10],[w79,w0,w118,w1,w2,w3,w10],[w0,w1,w2,w86,w3,w10,w127],[w262,w0,w1,w2,w3,w10,w127],[w63,w0,w1,w2,w3,w10,w127],[w63,w1,w2,w3,w10,w127],[w263,w1,w2,w3,w10,w127],[w0,w206,w1,w2,w3,w10,w127],[w76,w0,w1,w2,w3,w10,w127],[w0,w1,w336,w2,w3,w10,w127],[w0,w264,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 529) (nx := stop_x_6) (decHints stop_P 644 [15404107202502011740,8019886761505503191,11664143112728792536,17579170038105906678,3311771132552412991,13943952917933192750,14115089771717313732,6668525252284998852,16097664843655833782,6981342931833554402,3311943661399164459,3683707198029903406,10829858248644570614,3311973311858270057,7557848570918920093,17763005608500556511,9672472405152333069,7629906346927191014,11232786035675685599,14316289203407433209,7846079131656020469,3976104951871824607,16094856656466403245,7699018180160024290,7257070745481340086,10829862449126467147,5444022899786605753,9812772739093048822,7112000255070621919,7185037968970479147,3127335071097352927,16098922616241873590,15673335588787712994,3314964222862912218,15542451813461733857,10016279749603079093,6736045914166180025,16175658127556932367,4120214285564218257,1160114706976461023,1161697753600864289,3399641298480726017,4819917450488891,70667505470322879,16189332078368663538,10583230082874117156,13837531831352429254,16139563156408680488,18072874936472380658,210579209925189421,3665693435913959618,14611809005404429863,16347939167392631503,8489092016710138,18159111961416171554,631069236598534687,8613466303113594110,8063409134688345607,16149382560259759070,4175112899399786097,1112158174833545762,1227151436387660019,10127295896790969840,18071136466855824267,14907723056568641837,4251400325370479544,2382750582121412529,17298109627404871408,12907918733370236672,4261445536818212339,230292575349804091,827274890489561264,1083977774761278267,12685386204729508080,17514230099080216064,797138763901504304,779002747613383563,2349805040]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ stop_d_7_3)) ++ ((stop_d_7_4 ++ stop_d_7_5) ++ (stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 stop_l_7_3)) (LevelN_append (LevelN_append stop_l_7_4 stop_l_7_5) (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 175 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w23,w0,w1,w2,w3,w10,w127],[w0,w1,w302,w2,w3,w10,w127],[w24,w0,w1,w2,w3,w10,w127],[w27,w0,w1,w2,w3,w10,w127],[w54,w0,w1,w2,w3,w10,w127],[w54,w0,w1,w3,w10,w127],[w0,w1,w2,w21,w3,w10,w127],[w18,w0,w1,w2,w3,w10,w127],[w18,w0,w1,w3,w10,w127],[w40,w0,w1,w2,w3,w10,w127],[w92,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w3,w10,w310,w127],[w17,w0,w1,w2,w3,w10,w127],[w114,w0,w1,w2,w3,w10,w127],[w0,w36,w1,w2,w3,w10,w127],[w0,w1,w2,w71,w3,w10,w127],[w41,w0,w1,w2,w3,w10,w127],[w22,w0,w1,w2,w3,w10,w127],[w0,w1,w2,w19,w10,w127],[w0,w315,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 1633 [3436803968209457147,15834935255327814395,13239939900582318303,18087862134611701767,2295669876395798764,3386948655770630331,18090150441121808316,15793576026539754287,9202295850644058608,3446081490389450715,13671555943164271374,15785034363837340541,2265448811120950047,14046742290319334267,2235970007658942432,8606747736395674558,17590851199703380448,17446384545074065170,34629118845784146,1365119010800153840,39277856211849439,17590851173665866215,8142422227450716178,18096504519141621979,16208463541978299249,14393521434341948396,8976227973775014071,7129726461035663583,506384615574802427,4322184640128121902,8968856189696980255,2196900063180288944,16699623747635103687,558583207676050433,26775311684395132,15050871658016993566,10018460645369519626,7928444234036546000,8032072034573220543,17442204935262336891,1125088475442158880,1288062967876493554,1395853180110183345,2169838780088941342,135452130623454075,18098868153316611215,1463414994346512304,3171310392911719601,13596671148739727632,3170728407877780476,12759202493492284783,3175336877830902044,17492029356664602897,1625541694893346690,13793102666363539403,945522905843494939,17293957740830068495,13308079496688053467,11021082932593754348,16153288988718472748,1306499102116155409,8529667494718253296,13672252775781752951,2378183320039787440,15483510788895256609,2162263549734325003,832922012876939537,16285151693215873792,17449393068651192321,1223589035983756557,2214381302760544303,2170804360157319648,66351402422342385,17782123653871038498,149217016177233664,13484459059634560784,17495153010184036446,13979771509679714970,18199007671206350326,13627331634262044722,66351883458643648,14884358345427844975,7783886672378263238,1994831920665267696,1663994073060392721,12758980391861320465,16145455318440184600,10511532920839544347,137111341438507871,144410265215012734,1008754497758626048,12721329775305678862,16175507359787966216,17820740486950690863,1437177133573602573,1006792969528675824,2171262915391315742,16203720599813321184,9184822205887479297,16143700287620675440,16093628602511117042,1062852202786968960,144396672747634974,12817367693575372127,18146938238596218887,17023053230827417795,72620548287283200,1063377806169211003,802215821169963147,17811188962466598391,17573291000474906125,16203801985684660213,801080030644801011,16102480689863073970,8367111830084911840,16152707620625051648,553943237266558737,13773099187928337214,8636487303931559437,18243233061344702471,2305878201684835837,1233425439595626526,18428201888430682369,1126175545024962987,1301855379886123706,16261669197150518046,1225280279218206641,12889627526993483953,3030829782014075130,1085682608854141707,3076154594061921818,13051162480206330283,17443042544602969011,2106342246501712473,2455164491308515810,12402134391058453217,2466719811451273698,2455178756110815762,3323700173345007538,12837707469030998560,351909249694967992,2484612746808324610,178871979708833613,17641315697267180258,2620837350891335505,5556916188209074466,15119044580601843097,17641130036218919412,1318730200129575174,15677543646261027106,10745009341310508580,12759053923749073425,4030754757607693847,1006855280806900193,3395180234121411517,12732427404878785305,4587789435345692960,12732313840574765556,804365400413108512,17343937388557808299,12647228634674843491,2161657087224931832,9184241105132376037,4583427830820365808,16697552439658625525,6050163165279242224,6051071743124304495,17775953319628496654,4579307392947638135,9197750458104002997,11212722776854760952,1144006637379446079,34622521680659649,16175657855591964541,9078164105223407795,3318483356609926271,2172942692870168445,2199031342170624,32991522643196]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w0,w1,w2,w3,w10,w96,w127],[w167,w0,w1,w2,w3,w10,w127],[w97,w0,w1,w2,w3,w10,w127],[w0,w118,w1,w2,w3,w10],[w0,w1,w88,w2,w3,w10,w127],[w0,w1,w2,w3,w10,w57,w127],[w74,w0,w1,w2,w3,w10,w127],[w79,w0,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 175) (nx := stop_x_7) (decHints stop_P 714 [8007494629701913903,17297974325999976207,17297975081104829468,16424823694497935553,11460570215658266427,18144934672598829837,2355957906353913847,802222040869962272,13240089226712719538,16428039881068626416,17360334274739568511,18360084698709887937,2303583172372258753,16207341257666115772,12817825837566525121,15050833057474611984,13238248398335832250,13312428619377802944,12746577702925158576,5478469575746029808,17577632971861606144,14231177421242114224,14407274739952023284,5498037522715309248,12807959078439531019,17636108562012965664,792827378974801782,16153270570589485024,12682191459601665809,3598385656617455111,18429259669836648671,3315528918705274673,2295952751581924479,2162257914623046131,2246738971578916092,17806668266732985843,17478458021615173327,6911049878180827094,4607738454114105787,16140040046812067314,16096139618627482241,16071928767116801153,11477978362007975553,17469288105173255926,6987816474009190240,1124735470068891295,18108788234524516598,16168197222601312285,1864508104474890513,16117043950301904657,1007317444096488928,12817559637348966494,1157841892522647319,6777985716701989649,369046721350250976,13843240759680107807,16079468197361483786,13948174849510736017,12402088889642191112,1063449891610217631,10104140167996055026,77144041275889007,153159850385399825,14524630802070906802,17924934280612417816,1308498767077633293,1301841631813636113,1234293822140283678,16217375375830489265,1193615396235292961,16104017813255688734,17942939522450503392,2450571795612428724,16108815124926274224,12691149873999774865,12682155344110070791,80503071846730504,14612157332873945534,9358352489828453071,1153222848518080924,1007011646731788545,146989204]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 28 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[w0,w1,w2,w3,w10,w127]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 28) (nx := stop_x_8) (decHints stop_P 47 [17316184420746589967,8877436128357609250,10084401996992233246,8895719011715522334,17532323069009481595,8871681775026179969,10048368733710593822,131187243806]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def T_raw : Nat := 14183383970322907155
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 12 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 12 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 12) (p0 := 0) (p1 := 2) (p2 := 50) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_126977__k12

theorem PEqualNP.Outside.V_meta_126977__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14183383970322907155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14183383970322907155 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126977__k12.upper, PEqualNP.Outside.V_meta_126977__k12.lower⟩
