import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_133828__k13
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
def Ja : Nat := 0xaaaaaaaaaaaaaaaa
def Jb : Nat := 0xffff0000ffff0000
def Jc : Nat := 0xcccccccccccccccc
def Jd : Nat := 0xf0f0f0f0f0f0f0f0
def Je : Nat := 0xff00ff00ff00ff00
def Jf : Nat := 0xffffffff00000000
def Jg : Nat := 0xfcfcfcfcfcfcfcfc
def Jh : Nat := 0xffffffffff00ff00
def Ji : Nat := 0x3030303030303030
def Jj : Nat := 0x0c0c0c0c0c0c0c0c
def Jk : Nat := 0x3c3c3c3c3c3c3c3c
def Jl : Nat := 0xc0c0c0c0c0c0c0c0
def Jm : Nat := 0xfff0fff0fff0fff0
def Jn : Nat := 0xffffffffcccccccc
def Jo : Nat := 0xfffffffff0f0f0f0
def Jp : Nat := 0xa8a8a8a8a8a8a8a8
def Jq : Nat := 0xfffffffffcfcfcfc
def Jr : Nat := 0x0f0f0f0f0f000f00
def Js : Nat := 0x3333333333003300
def Jt : Nat := 0xcccccccccc00cc00
def Ju : Nat := 0xf0f0f0f0f000f000
def Jv : Nat := 0x00f000f000f000f0
def Jw : Nat := 0xf000f000f000f000
def Jx : Nat := 0x0f000f000f000f00
def Jy : Nat := 4278255360
def Jz : Nat := 0x0f0f0f0f0c0c0c0c
def JA : Nat := 0x3333333330303030
def JB : Nat := 0xffffffff0c0c0c0c
def JC : Nat := 0xffffffff30303030
def JD : Nat := 0xffff0000fcfc0000
def JE : Nat := 0x0000fff00000fff0
def JF : Nat := 0xccfcccfcccfcccfc
def JG : Nat := 0xcfcccfcccfcccfcc
def JH : Nat := 0xffffffff3c3c3c3c
def JI : Nat := 0x0303030303000300
def JJ : Nat := 0xcfcfcfcfcf00cf00
def JK : Nat := 0xf3f3f3f3f300f300
def JL : Nat := 0x0ff00ff00ff00ff0
def JM : Nat := 0x3f3f3f3f3c3c3c3c
def JN : Nat := 0xc3c3c3c3c300c300
def JO : Nat := 0xfffff0f0fffff0f0
def JP : Nat := 0xffffff00ffffff00
def JQ : Nat := 0xfcfcfcfcfc00fc00
def JR : Nat := 0xa0a0a0a0a0a0a0a0
def JS : Nat := 0xaafaaafaaafaaafa
def JT : Nat := 0xafaaafaaafaaafaa
def JU : Nat := 0xeeeeeeeeeeeeeeee
def JV : Nat := 0xffffffffc0c0c0c0
def JW : Nat := 0x0a0a0a0a0a0a0a0a
def JX : Nat := 0xffffffffff0cff0c
def JY : Nat := 0xffffffffff30ff30
def JZ : Nat := 0x00fc00fc00fc00fc
def J0 : Nat := 0x00ff00f000ff00f0
def J1 : Nat := 0x0f0f0f000f0f0f00
def J2 : Nat := 0xfcfcfcfcfcccfccc
def J3 : Nat := 0xfcfcfcfcfcf0fcf0
def J4 : Nat := 0xff0cff0cff0cff0c
def J5 : Nat := 0xff30ff30ff30ff30
def J6 : Nat := 0x0c0c0c0c0ccc0ccc
def J7 : Nat := 0x2222222222222222
def J8 : Nat := 0x3030303030f030f0
def J9 : Nat := 0x3c3c3c3cff3cff3c
def Ka : Nat := 0x3f3f3f3f3f003f00
def Kb : Nat := 0x8888888888888888
def Kc : Nat := 0xa0aaa0aaa0aaa0aa
def Kd : Nat := 0xaa0aaa0aaa0aaa0a
def Ke : Nat := 0xaaaaaaaaa8a8a8a8
def Kf : Nat := 0xfafafafafafafafa
def Kg : Nat := 0xfffff000fffff000
def Kh : Nat := 3435973836
def Ki : Nat := 4042322160
def Kj : Nat := 0x0c0c0c0cff0cff0c
def Kk : Nat := 0x30303030ff30ff30
def Kl : Nat := 0xcffccffccffccffc
def Km : Nat := 0xffccffccffccffcc
def Kn : Nat := 0xfffcfffcfffcfffc
def Ko : Nat := 0xfffffff0fffffff0
def Kp : Nat := 0xffaaffaaffaaffaa
def Kq : Nat := 0xffff00f0ffff00f0
def Kr : Nat := 0xffff0f00ffff0f00
def Ks : Nat := 0xffffffffcc00cc00
def Kt : Nat := 0xfffffffff000f000
def Ku : Nat := 0x5050505050505050
def Kv : Nat := 0xc0c0c0c0c000c000
def Kw : Nat := 0xcccccccccf00cf00
def Kx : Nat := 0xcf00cf00cf00cf00
def Ky : Nat := 0xf0f0f0f0f300f300
def Kz : Nat := 0xf300f300f300f300
def KA : Nat := 0xffffffffff3cff3c
def KB : Nat := 3472936704
def KC : Nat := 4076925696
def KD : Nat := 4279041804
def KE : Nat := 4281401136
def KF : Nat := 0xa00aa00aa00aa00a
def KG : Nat := 0xecececececececec
def KH : Nat := 0xeefeeefeeefeeefe
def KI : Nat := 0xefeeefeeefeeefee
def KJ : Nat := 0xff3cff3cff3cff3c
def KK : Nat := 0xffffffffcf00cf00
def KL : Nat := 0xfffffffff300f300
def KM : Nat := 3271607040
def KN : Nat := 4282187580
def KO : Nat := 1030792151280
def KP : Nat := 0x00000f0000000f00
def KQ : Nat := 0x0000f0f00000f0f0
def KR : Nat := 0x0000ff000000ff00
def KS : Nat := 0x0c0c0c0c0c000c00
def KT : Nat := 0x0f0c0f0c0f0c0f0c
def KU : Nat := 0x0f0f0f0f0ccc0ccc
def KV : Nat := 0x3030303030003000
def KW : Nat := 0x3330333033303330
def KX : Nat := 0x3333333330f030f0
def KY : Nat := 0xc0c0c0c0c0ccc0cc
def KZ : Nat := 0xc0c0c0c0c0f0c0f0
def K0 : Nat := 0xc300c300c300c300
def K1 : Nat := 0xc3c3c3c300000000
def K2 : Nat := 0xcfcfcfcf00000000
def K3 : Nat := 0xf0f0f000f0f0f000
def K4 : Nat := 0xf3f3f3f300000000
def K5 : Nat := 0xff00f000ff00f000
def K6 : Nat := 0xffffffffc300c300
def K7 : Nat := 0x000a000a000a000a
def K8 : Nat := 0x00aa00aa00aa00aa
def K9 : Nat := 0x00fa00fa00fa00fa
def Qa : Nat := 0x0f0a0f0a0f0a0f0a
def Qb : Nat := 0xaa00aa00aa00aa00
def Qc : Nat := 0xaaa0aaa0aaa0aaa0
def Qd : Nat := 0xcccccccc0c0c0c0c
def Qe : Nat := 0xccccccccc0c0c0c0
def Qf : Nat := 0xccccccfcccccccfc
def Qg : Nat := 0xcccccfcccccccfcc
def Qh : Nat := 0xcfcfcfcfcfcccfcc
def Qi : Nat := 0xeecceecceecceecc
def Qj : Nat := 0xeeeceeeceeeceeec
def Qk : Nat := 0xf0f0f0f030303030
def Ql : Nat := 0xf0f0f0f0c0c0c0c0
def Qm : Nat := 0xf3f3f3f3f3f0f3f0
def Qn : Nat := 0xffc0ffc0ffc0ffc0
def Qo : Nat := 4244438268
def Qp : Nat := 4291624908
def Qq : Nat := 4293984240
def Qr : Nat := 0x00cc00cc00cc00cc
def Qs : Nat := 0x4444444444444444
def Qt : Nat := 0x8a8a8a8a8a8a8a8a
def Qu : Nat := 0xa2a2a2a2a2a2a2a2
def Qv : Nat := 0xb0b0b0b0b0b0b0b0
def Qw : Nat := 0xd0d0d0d0d0d0d0d0
def Qx : Nat := 0xf0fff000f0fff000
def Qy : Nat := 0xff0ff000ff0ff000
def Qz : Nat := 0xffffffff00cc00cc
def QA : Nat := 0xffffffff00f000f0
def QB : Nat := 4294770684
def QC : Nat := 0x0000f0000000f000
def QD : Nat := 0x0000fffc0000fffc
def QE : Nat := 0x0f0f0f0f0cfc0cfc
def QF : Nat := 0x2022202220222022
def QG : Nat := 0x2202220222022202
def QH : Nat := 0x2a2a2a2a2a2a2a2a
def QI : Nat := 0x3333333330fc30fc
def QJ : Nat := 0x3c3c3c3c3cfc3cfc
def QK : Nat := 0x3f3c3f3c3f3c3f3c
def QL : Nat := 0x3f3f3f3f3cfc3cfc
def QN : Nat := 0x7070707070707070
def QO : Nat := 0xa8a8a8a8a8aaa8aa
def QP : Nat := 0xaaaaaafaaaaaaafa
def QQ : Nat := 0xaaaaafaaaaaaafaa
def QR : Nat := 0xbabababababababa
def QS : Nat := 0xc0c0c0c0c300c300
def QT : Nat := 0xc3c3c3c3c3c0c3c0
def QU : Nat := 0xccc0ccc0ccc0ccc0
def QV : Nat := 0xccccccccfcfcfcfc
def QW : Nat := 0xcececececececece
def QX : Nat := 0xcfcfcfcfcf0ccf0c
def QY : Nat := 0xdcdcdcdcdcdcdcdc
def QZ : Nat := 0xf0c0f0c0f0c0f0c0
def Q0 : Nat := 0xf0f0f0f0fcfcfcfc
def Q1 : Nat := 0xf2f2f2f2f2f2f2f2
def Q2 : Nat := 0xf3f3f3f3f330f330
def Q3 : Nat := 0xfaaafaaafaaafaaa
def Q4 : Nat := 0xfffafffafffafffa
def Q5 : Nat := 0xffff000affff000a
def Q6 : Nat := 0xffffffff00fc00fc

def s0_T : Nat := 0x7e7e7e7e7e7e7e7e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 (ofL [1365]) (ofL [4095]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14,15]]
def s0_d_2 : List (List Nat) := [[Kb,JU,Jd],[Qt,Jc,Jd],[0x8c8c8c8c8c8c8c8c,Ja,Jd],[JR,Jc,Kf],[Qu,Jc,Jd],[Ja,Qv,Jc],[Ja,Jl,Jg],[Ja,0xc4c4c4c4c4c4c4c4,Jd],[Ja,Jc,Qw],[Ja,Jc,Q1],[Ja,Jc,0xf4f4f4f4f4f4f4f4],[Ja,QW,Jd],[Ja,QY,Jd],[0xaeaeaeaeaeaeaeae,Jc,Jd],[QR,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[JW,Ja,Jc,Jd],[Jj,Ja,Jc,Jd],[J7,Ja,Jc,Jd],[Ji,Ja,Jc,Jd],[Qs,Ja,Jc,Jd],[Ku,Ja,Jc,Jd],[Kb,Ja,Jc,Jd],[JR,Ja,Jc,Jd],[Ja,Jl,Jc,Jd],[Ja,Jc,JU,Jd],[Ja,Jc,Jd,Kf],[Ja,Jc,Jd,Jg]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 19 [0xb6a33b8952b70b4b,553783361]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[Ja,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 13 [0x0130b860a754921b]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 0xe8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,32,64,128]
def s1_QM : List Nat := [1,2,4,16]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3 : List (List Nat) := [[Ja,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32]
def s2_QM : List Nat := [1,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[Ja,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 0x027e027e027e027e
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (255,5,[0,1,2],false) := mkSlice (w := 0) s3_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (43690,4,[1,2,3],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_3 : SliceProp true s3_R s3_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(255,5,[0,1,2],false),(43690,4,[1,2,3],true),(3855,3,[0,1,3],false),(13107,3,[0,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  unfold s3_Z
  simp only [List.forall_mem_cons]
  exact ⟨s3_s_0,s3_s_1,s3_s_2,s3_s_3,by simp⟩
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[(1,1,2)]),(0,[(2,0,2)]),(0,[]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[(1,1,2),(0,1,2)]),(0,[(2,1,2)]),(0,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,1,2)]),(0,[(2,1,2),(3,3,0)]),(0,[(3,1,2),(3,3,0)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,9],[0,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,512]
def s3_QM : List Nat := [1,128,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 15 15 511 7 9 512 (ofL [18049651735527937]) (ofL [1152921504606846975,7]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[1,0,2,15,16,17,18,20,21,3,19,22,23,6,25,4],[7,9,10,11,24,28,32,5,8,12,13,14,26,27,29,30],[31,33,34,35,36,37]]
def s3_d_2 : List (List Nat) := [[JZ,JW,Kb],[JZ,J7,JR],[0x8282828282828282,Jg,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[JZ,JW,Ja,Jc],[JZ,J7,Ja,Jd],[JZ,Kb,Ja,Jd],[JZ,JR,Ja,Jc],[JZ,Ja,Jl,Jg],[JW,Kb,Jg,Je],[J7,JR,Jg,Je],[QH,Ja,Jg,Je],[Jk,Ja,Jg,Je],[Ja,Jc,Jd,0xff02ff02ff02ff02]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 8 [1412707382]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 10 = s3_d_3.length := rfl
def s3_d_4 : List (List Nat) := [[JZ,Ja,Jc,Jd],[JZ,Ja,Jc,Jd,Jg],[0x0202020202020202,Ja,Jc,Jd,Je],[JW,Ji,Ja,Jc,Je],[JW,Kb,Jc,Jd,Je],[JW,Ja,Jc,Jg,Je],[Jj,J7,Ja,Jd,Je],[J7,JR,Jc,Jd,Je],[J7,Ja,Jd,Jg,Je],[QH,Ja,Jc,Jd,Je],[Kb,Ja,Jd,Jg,Je],[Qt,Ja,Jc,Jd,Je],[Qt,Jc,Jd,Je],[JR,Ja,Jc,Jg,Je],[Qu,Ja,Jc,Jd,Je],[Qu,Jc,Jd,Je],[Jp,Ja,Jc,Jd,Je],[Ja,Jl,Jg,Je],[Ja,Jc,QW,Jd,Je],[Ja,Jc,KG,Jd,Je],[Ja,Jc,Jd,Q1,Je],[Ja,Jc,Jd,0xf8f8f8f8f8f8f8f8,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 10) (nx := s3_x_3) (decHints s3_P 35 [0x3707129ba936453b,0xb6800c570b481802,115345132319]) s3_cfg s3_l_3 s3_n_3 rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_4 : 22 = s3_d_4.length := rfl
def s3_d_5 : List (List Nat) := [[JW,Ja,Jc,Jd,Je],[Jj,Ja,Jc,Jd,Je],[J7,Ja,Jc,Jd,Je],[Ji,Ja,Jc,Jd,Je],[Kb,Ja,Jc,Jd,Je],[JR,Ja,Jc,Jd,Je],[Ja,Jl,Jc,Jd,Je],[Ja,Jc,Jd,Jg,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 22) (nx := s3_x_4) (decHints s3_P 101 [0x4b212a4b256c01ac,0xb1806b94c3c02067,0xb2b0b202b58c1206,0x0615b092c1c12181,0xa2028b19c02b05b1,0xb27b207c1218b03b,0x10eb109b217bab10,0xb10525c7ab1b3bbb,881889547]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
def s3_x_5 := toC16 s3_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_5 : 8 = s3_d_5.length := rfl
def s3_d_6 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_6 : LevelN true s3_T 6 s3_d_6 := levelStep_fast (nl := 8) (nx := s3_x_5) (decHints s3_P 11 [0x00640b8cb3752a1b]) s3_cfg s3_l_5 s3_n_5 rfl (by decide +kernel)
def s3_x_6 := toC16 s3_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_6 : 1 = s3_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T : Nat := 0x00021ffe00021ffe
def s4_R : List Nat := [0,1,2,3,4]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (572662306,4,[2,3,4],true) := mkSlice (w := 1) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (983055,3,[0,1,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_5 : SliceProp true s4_R s4_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_6 : SliceProp true s4_R s4_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
def s4_Z : List SliceD := [(858993459,7,[0,2,3,4],false),(13107,5,[0,2,3],false),(21845,5,[1,2,3],false),(572662306,4,[2,3,4],true),(983055,3,[0,1,4],false),(3342387,3,[0,2,4],false),(50529027,3,[0,3,4],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨s4_s_0,s4_s_1,s4_s_2,s4_s_3,s4_s_4,s4_s_5,s4_s_6,by simp⟩
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(5,[]),(6,[]),(1,[]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(2,[(2,1,2),(1,3,0)]),(2,[(3,1,2),(1,3,0)]),(2,[(1,1,2),(0,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(0,1,2),(1,4,3)]),(0,[]),(0,[(3,1,2),(1,4,3)]),(0,[(2,1,2),(1,4,3)]),(0,[(3,1,2),(1,2,3)]),(0,[(2,1,2),(1,1,3)]),(0,[(1,1,3),(2,4,2)]),(0,[(1,2,3),(2,4,1)]),(0,[(1,1,2),(0,1,2),(1,5,3)]),(0,[(1,1,2),(2,4,3)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,2,3),(1,4,1)]),(0,[(1,1,2),(1,1,3)]),(0,[(2,1,3),(1,4,2)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,2,3),(1,1,2)]),(0,[(2,1,3),(1,1,2)]),(0,[(0,1,2),(1,1,2),(3,4,5)]),(0,[(2,0,2),(3,1,2)]),(0,[(3,1,2),(3,4,0)]),(0,[(2,0,1),(2,1,2)]),(0,[(2,1,2),(3,4,0)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,17],[0,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,131072]
def s4_QM : List Nat := [1,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 40 40 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,2,1,7,4,8,3,6,9,10,11,5,12,42,49,50],[44,46,63,17,40,56,58,62,71,14,43,45,48,52,57,73],[78,16,41,47,53,55,67,68,69,72,77,51,54,59,61,64],[65,66,70,75,76,87,93,94,118,13,15,24,25,26,60,74],[82,83,86,88,90,91,92,95,99,107,108,111,117,119,20,21],[22,23,28,29,30,79,80,81,84,85,89,96,97,98,100,101],[102,109,110,113,114,115,120,121,123,124,125,18,19,27,31,32],[33,34,35,37,39,103,104,105,106,112,116,122,132,133,134,135],[136,137,138,139,36,38,126,127,128,129,130,131,140,141,142]]
def s4_d_3 : List (List Nat) := [[0x2002200220022002,Kl,Jw,Jb],[JF,0xe0fee0fee0fee0fe,Je,Jb],[JG,0xef0eef0eef0eef0e,Jd,Jb],[Kl,0xeffeeffeeffeeffe,Jw,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 4 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[QD,Ja,JF,Jd,Je],[QD,Ja,JG,Jd,Je],[0x00ee00ee00ee00ee,JG,KI,Jd,Jb],[Jv,QF,JG,Jd,Jb],[Jv,JG,KI,Jd,Jb],[K9,Ja,JG,Jd,Jb],[J0,Ja,Qg,Jd,Jb],[J0,Ja,JG,Jd,Jb],[J0,QQ,Jc,Jd,Jb],[J0,JT,Jc,Jd,Jb],[0x00ff0ff000ff0ff0,Ja,Jc,Jd,Jb],[0x0e0e0e0e0e0e0e0e,JF,KH,Je,Jb],[Jx,QG,JF,Je,Jb],[Jx,JF,KH,Je,Jb],[Qa,Ja,JF,Je,Jb],[J1,Ja,Qf,Je,Jb],[J1,Ja,JF,Je,Jb],[J1,QP,Jc,Je,Jb],[J1,JS,Jc,Je,Jb],[0x0f0f0ff00f0f0ff0,Ja,Jc,Je,Jb],[0x0ffa0ffa0ffa0ffa,Ja,Jc,Jm,Jb],[0x0fff0ff00fff0ff0,Ja,Jc,Jm,Jb],[Ja,Jc,Jm,Jb,0xffff0ff0ffff0ff0],[Ja,JF,Je,Qy,Jb],[Ja,JF,Je,Jb,Kr],[Ja,JF,Je,Jb,Kg],[Ja,JG,Jd,Qx,Jb],[Ja,JG,Jd,Jb,Kq],[Ja,JG,Jd,Jb,Kg],[Ja,Kl,Jw,Jb],[JS,Jc,Je,Qy,Jb],[JS,JF,Je,Jb,JO],[JT,Jc,Jd,Qx,Jb],[JT,JG,Jd,Jb,JP],[JF,KH,Je,Jb,JO],[JG,KI,Jd,Jb,JP],[KH,Jd,Je,Kn,Jb],[KI,Jd,Je,Kn,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 4) (nx := s4_x_3) (decHints s4_P 9 [0x00a6949bfb7c2b5b]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 38 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[KO,J1,Ja,Jc,Je,Jb],[KP,J0,Ja,Jc,Jd,Jb],[QC,Ja,Jc,Jm,Jb],[KQ,Ja,JF,Je,Jb],[KR,Ja,JG,Jd,Jb],[Jv,Qa,Ja,Jc,Je,Jb],[Jv,J1,Ja,Jc,Je,Jb],[Jv,Ja,Jc,Je,Qy,Jb],[Jv,Ja,Jc,Je,Jb,Kr],[Jv,Ja,Jc,Je,Jb,Kg],[Jv,Ja,Jc,Jm,Jb,JO],[Jv,Ja,JF,Je,Jb,JO],[Jv,Ja,JG,Jd,Jb],[Jv,JS,Jc,Je,Jb,JO],[K9,Jx,Ja,Jc,Jd,Jb],[K9,Ja,Jc,Jd,Jm,Jb],[J0,Jx,Ja,Jc,Jd,Jb],[J0,Ja,Jc,Jd,Jm,Jb],[J0,Ja,Jc,Jd,Jb,Ko],[J0,Ja,Jc,Jm,Jb,JO],[Jx,Ja,Jc,Jd,Qx,Jb],[Jx,Ja,Jc,Jd,Jb,Kq],[Jx,Ja,Jc,Jd,Jb,Kg],[Jx,Ja,Jc,Jm,Jb,JP],[Jx,Ja,JF,Je,Jb],[Jx,Ja,JG,Jd,Jb,JP],[Jx,JT,Jc,Jd,Jb,JP],[Qa,Ja,Jc,Je,Jm,Jb],[J1,Ja,Jc,Je,Jm,Jb],[J1,Ja,Jc,Je,Jb,Ko],[J1,Ja,Jc,Jm,Jb,JP],[JL,Ja,Jc,Jw,Jb],[JL,Ja,Jc,Jd,Jb],[JL,Ja,Jc,Je,Jb],[JL,Ja,Jc,Jm,Jb],[QF,JG,Jd,Je,Jb],[QG,JF,Jd,Je,Jb],[Kc,JG,Jd,Je,Jb],[Kd,JF,Jd,Je,Jb],[Ja,JS,JF,Jd,Je,Jb],[Ja,JT,JG,Jd,Je,Jb],[Ja,Jc,Jw,Q3,Jm,Jb],[Ja,Jc,Jw,Kf,Jm,Jb],[Ja,Jc,Jw,Kp,Jm,Jb],[Ja,Jc,Jw,Jm,Q4,Jb],[Ja,Jc,Jw,Jm,Jb,Kg],[Ja,Jc,Jw,Jm,Jb,JO],[Ja,Jc,Jw,Jm,Jb,JP],[Ja,Jc,Jw,Jm,Jb,Ko],[Ja,Jc,K3,Je,Jb,Ko],[Ja,Jc,K3,Jm,Jb],[Ja,Jc,K3,Jm,Jb,JP],[Ja,Jc,Jd,K5,Jb,Ko],[Ja,Jc,Jd,Je,Kq,JP],[Ja,Jc,Jd,Je,Kr,JO],[Ja,Jc,Jd,Jm,Jb,Kq],[Ja,Jc,Jd,Jm,Jb,Kg],[Ja,Jc,K5,Jm,Jb],[Ja,Jc,K5,Jm,Jb,JO],[Ja,Jc,Je,Jm,Jb,Kr],[Ja,Jc,Je,Jm,Jb,Kg],[Ja,Jc,Jm,Jb,Kg],[Ja,Qf,Jd,Je,Jb],[Ja,Qf,Jd,Je,Jb,JP],[Ja,Qg,Jd,Je,Jb],[Ja,Qg,Jd,Je,Jb,JO],[Ja,JF,KH,Jd,Je,Jb],[Ja,JF,Jw,Je,Jb],[Ja,JF,Jd,Kf,Je,Jb],[Ja,JF,Jd,Je,Kp,Jb],[Ja,JF,Jd,Je,Kn,Jb],[Ja,JF,Jd,Je,Jb,Kq],[Ja,JF,Jd,Je,Jb,0xffffccfcffffccfc],[Ja,JF,Jd,Je,Jb,JO],[Ja,JF,Jd,Je,Jb,JP],[Ja,JF,Je,Jb,JO],[Ja,JG,KI,Jd,Je,Jb],[Ja,JG,Jw,Jd,Jb],[Ja,JG,Jd,Kf,Je,Jb],[Ja,JG,Jd,Je,Kp,Jb],[Ja,JG,Jd,Je,Kn,Jb],[Ja,JG,Jd,Je,Jb,Kr],[Ja,JG,Jd,Je,Jb,0xffffcfccffffcfcc],[Ja,JG,Jd,Je,Jb,JO],[Ja,JG,Jd,Je,Jb,JP],[Ja,JG,Jd,Jb,JP],[Ja,0xecfcecfcecfcecfc,Jd,Je,Jb],[Ja,0xefccefccefccefcc,Jd,Je,Jb],[Ja,Jd,0xfcfcccfcfcfcccfc,Je,Jb],[Ja,Jd,Je,0xffcccfccffcccfcc,Jb],[QP,Jc,Jd,Je,Jb,JP],[QQ,Jc,Jd,Je,Jb,JO],[JS,Jc,Jd,Je,Jb,Kq],[JS,Jc,Jd,Je,Jb,JO],[JS,Jc,Jd,Je,Jb,JP],[JS,JF,Jd,Je,Jb],[JT,Jc,Jd,Je,Jb,Kr],[JT,Jc,Jd,Je,Jb,JO],[JT,Jc,Jd,Je,Jb,JP],[JT,JG,Jd,Je,Jb],[JF,KH,Jd,Je,Jb],[JG,KI,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 38) (nx := s4_x_4) (decHints s4_P 184 [0xb06b1c4bac3c2d5c,0xdabbb1d16a049041,0xc07b9db5d4d1b7b7,0xb1b0c17ddb2fb5bb,0x9c4d0ccbc6dec8c3,0xc73f0ec4c6da4c2c,0xb6a6a73fcb06040d,0xf904a0692c4949af,0x064b020f02d3d430,0xac4020f1b20f020f,0xd1d45d64a4f096b6,0x940fab090909b969,0x4fc0c6cc4694f0a0,0x040a8d8c0a0a07ca,0xc3c0a06904a40696,0xd494c063bdb04bb1,0x6a6fca40f9c0d499,9263915]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_5 : 102 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[KO,Ja,Jc,Jd,Je,Jb],[KO,Ja,Jc,Jd,Je,Jb,JP],[KP,Ja,Jc,Jd,Je,Jb],[KP,Ja,Jc,Jd,Je,Jb,JO],[QC,Ja,Jc,Jd,Je,Jb],[KQ,Jv,Ja,Jc,Je,Jb],[KQ,Ja,Jc,Jd,Je,JO],[KQ,Ja,Jc,Je,Jm,Jb],[KR,Jx,Ja,Jc,Jd,Jb],[KR,Ja,Jc,Jd,Je,JP],[KR,Ja,Jc,Jd,Jm,Jb],[JE,Ja,Jc,Jd,Je,Jb],[Jv,Jx,Ja,Jc,Jd,Jb],[Jv,Jx,Ja,Jc,Je,Jb],[Jv,Kd,Jc,Jd,Je,Jb],[Jv,Ja,JS,Jc,Jd,Je,Jb],[Jv,Ja,Jc,Jw,Je,Jb],[Jv,Ja,Jc,Jd,Kf,Je,Jb],[Jv,Ja,Jc,Jd,Je,Kp,Jb],[Jv,Ja,Jc,Jd,Je,Jb,Kq],[Jv,Ja,Jc,Jd,Je,Jb,JO],[Jv,Ja,Jc,Jd,Je,Jb,JP],[Jv,Ja,Jc,Jd,Jm,Jb],[Jv,Ja,Jc,Je,Jb,JO],[Jv,Ja,JF,Jd,Je,Jb],[Jv,JS,Jc,Jd,Je,Jb],[K9,Ja,Jc,Jd,Je,Jb],[J0,Ja,Jc,Jd,Je,Jb],[J0,Ja,Jc,Jd,Je,Jb,JO],[Jx,Kc,Jc,Jd,Je,Jb],[Jx,Ja,JT,Jc,Jd,Je,Jb],[Jx,Ja,Jc,Jw,Jd,Jb],[Jx,Ja,Jc,Jd,Kf,Je,Jb],[Jx,Ja,Jc,Jd,Je,Kp,Jb],[Jx,Ja,Jc,Jd,Je,Jb,Kr],[Jx,Ja,Jc,Jd,Je,Jb,JO],[Jx,Ja,Jc,Jd,Je,Jb,JP],[Jx,Ja,Jc,Jd,Jb,JP],[Jx,Ja,Jc,Je,Jm,Jb],[Jx,Ja,JG,Jd,Je,Jb],[Jx,JT,Jc,Jd,Je,Jb],[Qa,Ja,Jc,Jd,Je,Jb],[J1,Ja,Jc,Jd,Je,Jb],[J1,Ja,Jc,Jd,Je,Jb,JP],[0xa0f0a0f0a0f0a0f0,Ja,Jc,Jd,Je,Jb],[Ja,0xaf00af00af00af00,Jc,Jd,Je,Jb],[Ja,Jc,Jw,Jd,Q3,Je,Jb],[Ja,Jc,Jw,Jd,Kf,Je,Jb],[Ja,Jc,Jw,Jd,Je,Kp,Jb],[Ja,Jc,Jw,Jd,Je,Jb,Kg],[Ja,Jc,Jw,Jd,Je,Jb,JO],[Ja,Jc,Jw,Jd,Je,Jb,JP],[Ja,Jc,Jw,Jd,Jm,Jb],[Ja,Jc,Jw,Je,Jm,Jb],[Ja,Jc,Jw,Jm,Jb],[Ja,Jc,0xf0a0f0a0f0a0f0a0,Jd,Je,Jb],[Ja,Jc,0xf0f000f0f0f000f0,Jd,Je,Jb],[Ja,Jc,K3,Jd,Je,Jb],[Ja,Jc,K3,Jd,Je,Jb,JP],[Ja,Jc,Jd,0xf0f0fff0f0f0fff0,Je,Jb],[Ja,Jc,Jd,0xf5f0f5f0f5f0f5f0,Je,Jb],[Ja,Jc,Jd,0xfa00fa00fa00fa00,Je,Jb],[Ja,Jc,Jd,Kf,Je,Jm,Jb],[Ja,Jc,Jd,0xff000f00ff000f00,Je,Jb],[Ja,Jc,Jd,K5,Je,Jb],[Ja,Jc,Jd,K5,Je,Jb,JO],[Ja,Jc,Jd,Je,0xff00fff0ff00fff0,Jb],[Ja,Jc,Jd,Je,0xff50ff50ff50ff50,Jb],[Ja,Jc,Jd,Je,Kp,Jm,Jb],[Ja,Jc,Jd,Je,Jm,Q4,Jb],[Ja,Jc,Jd,Je,Jm,Jb,JO],[Ja,Jc,Jd,Je,Jm,Jb,JP],[Ja,Jc,Jd,Je,Jm,Jb,Ko],[Ja,Jc,Jd,Je,Jb,Kq],[Ja,Jc,Jd,Je,Jb,Kr],[Ja,Jc,Jd,Je,Jb,Kg],[Ja,Jc,Jd,Je,Jb,JO,Ko],[Ja,Jc,Jd,Je,Jb,JP,Ko],[Ja,Jc,Jd,Je,Jb,Ko],[Ja,Jc,Jd,Jm,Jb,JP],[Ja,Jc,Je,Jm,Jb,JO],[Ja,JF,Jd,Je,Jb],[Ja,JG,Jd,Je,Jb],[JS,Jc,Jd,Je,Jb],[JT,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 102) (nx := s4_x_5) (decHints s4_P 704 [0x4f450152f451035f,0x6319b0bd70ba3f2f,0x0bc3f205f6301b3f,0x022b0680687c0cd7,0x0420b420fb42061f,0x037063f263f72b02,0x0620b6205b62051f,0x3f7053f253f72b02,0x402c43dec023f702,0x3f015061c04d64c0,0x1a1f505093f505c9,0xf0f213b68b42e0f4,0x14f0c057162f2181,0xf05020c0f41f01f5,0x234f04b80b82f224,0x208b6b05bd70b92f,0xf61f0d9c54b04c0f,0x1f061f8c891f4ba2,0x01fe0f06c5c944fa,0x514f0144f450d049,0x1510151051019c04,0x581fbb0500f51dac,0xb2d05ab3c00f500f,0x83f30fc83f0137cb,0x8b6211f61b1f3030,0xf211d0371dd21cb4,0x0f31fc2f354f8121,0x70bd2f264f03020d,0x80be2f274fab03cd,0x7bf2f51f5d6d307b,0xf208b051f30f871f,0xbfca84fb1f7b06d0,0xf635d06ac2f11f0e,0x31016d06354f0184,0xc10f30cbc1303130,0x6bcc10f310f3037d,0x7b4f10519bdc7d83,0x30c4f10310156015,0x0f3050f50c1f9034,0xad370fe1f50cb3b6,0x0f02fec0450f1b8b,0x2f4c0660f1b8b1b7,0xf1b6c1f1b8b1bad3,0xe1f40fdb08b1b0d1,0x8011b080f1b2b42f,0x05741d4f45101480,0xa0f3890f08024845,0x1747043f743f0f1f,0x167ac50f08017470,0x868630201e4f6310,0x33f0b0f22f5812f0,0x7bc60f07017033f7,0xc04b70f2acbcd1f0,0xc80f57cc07bad373,0xdc0f41f541f203cc,0xf331f000f75bd803,0x8010f73cd1cd0f31,0x2f32f02f03f803f0,0xbbb0f303050cb3b4,0x381f781f05dcf1f0,0x7b371f271f0bb5dc,0x0207027d90fa0f07,0xf22f074b591f291f,0x5fd3f90207022d12,0x49062f949f0f49d1,0xf4de0f09e3f4072f,0x3fa9092f9fba2f82,0x0a21f0dda68d25ff,0xc11f0a04f6b2feba,0x1a5b0f2fe2fad2f2,0x364f015034f524f0,198479]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_6 : 85 = s4_d_6.length := rfl
def s4_d_7 : List (List Nat) := [[KQ,Ja,Jc,Jd,Je,Jb],[KR,Ja,Jc,Jd,Je,Jb],[Jv,Ja,Jc,Jd,Je,Jb],[Jx,Ja,Jc,Jd,Je,Jb],[Ku,Ja,Jc,Jd,Je,Jb],[0x5500550055005500,Ja,Jc,Jd,Je,Jb],[Ja,Jc,Jw,Jd,Je,Jb],[Ja,Jc,Jd,Kf,Je,Jb],[Ja,Jc,Jd,Je,Kp,Jb],[Ja,Jc,Jd,Je,Jm,Jb],[Ja,Jc,Jd,Je,Jb,JO],[Ja,Jc,Jd,Je,Jb,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_7 : LevelN true s4_T 7 s4_d_7 := levelStep_fast (nl := 85) (nx := s4_x_6) (decHints s4_P 294 [0x3f9bd3f5b00b2f2f,0x6b20c8c00b26b0ba,0xb0b02f2bd0f5b00b,0xdac53b21c4b00b23,0xf4d6c21d510d2f15,0xf2d5edcb0fdab0c2,0x0bb543c56c59b082,0xb30f9c2ccbab06c5,0xf1b1f7d3503d50c7,0x04fa1feb2dc310e2,0x2f40f3fddb0ed5c0,0x3034c0ec3eb32b09,0x9d38d9c2c5cdb0eb,0x2e1fe0f12131c0fc,0x12d1f32f12012121,0x108170f8fd201212,0xcab0fd8080f84ad8,0x5b0a2ff1f8ebdb06,0x90fdbabcdbdb0f08,0xad2121212180a0f8,0x2126d42f1ec3c52f,0xf4cbbf0f80f12121,0xf0f052f7ed2c1fc0,0x0f0ed7107162f207,0x2f05ceb5ccbcdbdb,0x01f0cb6c078cb2f7,0xb70d0dde3f74b21f,0x30fb2f72f90f0b20,0xdf3fb3fc3f6b8d7b,0x0f0b26bbccc2bfbd,0x22ffc9d3d21f01fa,0xf60f9b7cdd11f12f,3881808]) s4_cfg s4_l_6 s4_n_6 rfl (by decide +kernel)
def s4_x_7 := toC16 s4_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_7 : 12 = s4_d_7.length := rfl
def s4_d_8 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_8 : LevelN true s4_T 8 s4_d_8 := levelStep_fast (nl := 12) (nx := s4_x_7) (decHints s4_P 17 [0x3f0c1c5b8c213f2c,0x0d9b4b2fb2b3b6b1,124]) s4_cfg s4_l_7 s4_n_7 rfl (by decide +kernel)
def s4_x_8 := toC16 s4_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_8 : 1 = s4_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 9 := lowSearch s4_B s4_l_8 (by decide +kernel)

def s5_T : Nat := 0x6666666666666666
def s5_R : List Nat := [0,1]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 3 2 2 4 (ofL [5]) (ofL [15]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[Ja,Jc]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 0x1ff21ff21ff21ff2
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (13107,5,[0,2,3],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (17476,3,[2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (34952,3,[2,3],false) := mkSlice (w := 3) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(13107,5,[0,2,3],false),(17476,3,[2,3],false),(34952,3,[2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨s6_s_0,s6_s_1,s6_s_2,by simp⟩
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[(3,1,2)]),(2,[]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(0,[(0,1,2)]),(0,[]),(0,[(3,1,2),(1,3,0)]),(0,[(3,1,2),(3,3,0)]),(0,[(2,1,2),(1,3,0)]),(0,[(2,1,2),(3,3,0)])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12],[0,2,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096]
def s6_QM : List Nat := [1,4,8,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 12 12 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,15,16,1,13,3,4,5,6,12,14,20,21,7,9],[11,24,25,26,8,10,17,18,19,22,23,27]]
def s6_d_3 : List (List Nat) := [[JL,Ja,Jc,Jw],[JL,Ja,Jc,Jd],[JL,Ja,Jc,Je],[JL,Ja,Jc,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 4 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[Jv,Jx,Ja,Jc,Jd],[Jv,Jx,Ja,Jc,Je],[Jv,Kd,Jc,Jd,Je],[Jv,Ja,Jc,Jw,Je],[Jv,Ja,Jc,Jd,Jm],[Jv,Ja,JF,Jd,Je],[Jv,JS,Jc,Jd,Je],[Jx,Kc,Jc,Jd,Je],[Jx,Ja,Jc,Jw,Jd],[Jx,Ja,Jc,Je,Jm],[Jx,Ja,JG,Jd,Je],[Jx,JT,Jc,Jd,Je],[Ja,Jc,Jw,Jd,Jm],[Ja,Jc,Jw,Je,Jm],[Ja,Jc,Jw,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 4) (nx := s6_x_3) (decHints s6_P 26 [0xab15b0165b010b53,0x60b59b14b0164b01,42]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_4 : 15 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[Jv,Ja,Jc,Jd,Je],[Jx,Ja,Jc,Jd,Je],[Ja,Jc,Jw,Jd,Je],[Ja,Jc,Jd,Je,Jm]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 15) (nx := s6_x_4) (decHints s6_P 67 [0x9270bb400b1cb00c,0xb60db1fb05a32783,0x5a2b1b491b82b40e,0xb7b6b41b72910109,0x8b7b6b8101081b28,925582003]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 4 = s6_d_5.length := rfl
def s6_d_6 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 4) (nx := s6_x_5) (decHints s6_P 15 [0x20b3b101010103b3,90]) s6_cfg s6_l_5 s6_n_5 rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 0xacacacacacacacac
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 (ofL [4369]) (ofL [65535]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[Ja,Jc,Jd]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_2 : 1 = s7_d_2.length := rfl
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 0xebe8ebe8ebe8ebe8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,4,[0,1,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (21760,3,[1,2],true) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
def s8_Z : List SliceD := [(255,4,[0,1,2],false),(3855,3,[0,3,1],false),(13107,3,[0,3,2],false),(21760,3,[1,2],true)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  unfold s8_Z
  simp only [List.forall_mem_cons]
  exact ⟨s8_s_0,s8_s_1,s8_s_2,s8_s_3,by simp⟩
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,5,6,7,8,9,11,13,14,15],[0,1,2,4,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,64,128,256,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 63 10 6 64 (ofL [18300341342965825]) (ofL [1152921504606846975]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,2,1,4,5,3]]
def s8_d_3 : List (List Nat) := [[0x5454545454545454,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[Ja,Jc,Jd,Jg,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 6 [1057540]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 1) (nx := s8_x_4) (decHints s8_P 9 [4312084996]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 0x00021ff200021ff2
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (65535,7,[0,1,2,3],false) := mkSlice (w := 0) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (858993459,7,[0,2,3,4],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (2863311530,6,[4,2,3,1],true) := mkSlice (w := 1) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (572662306,4,[2,3,4],true) := mkSlice (w := 1) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_4 : SliceProp true s9_R s9_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_5 : SliceProp true s9_R s9_T (11141290,3,[4,1,2],true) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_6 : SliceProp true s9_R s9_T (50529027,3,[0,3,4],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_7 : SliceProp true s9_R s9_T (168430090,3,[4,1,3],true) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_8 : SliceProp true s9_R s9_T (17476,3,[2,3],false) := mkSlice (w := 2) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_9 : SliceProp true s9_R s9_T (34952,3,[2,3],false) := mkSlice (w := 3) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(65535,7,[0,1,2,3],false),(858993459,7,[0,2,3,4],false),(2863311530,6,[4,2,3,1],true),(572662306,4,[2,3,4],true),(3342387,3,[0,2,4],false),(11141290,3,[4,1,2],true),(50529027,3,[0,3,4],false),(168430090,3,[4,1,3],true),(17476,3,[2,3],false),(34952,3,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨s9_s_0,s9_s_1,s9_s_2,s9_s_3,s9_s_4,s9_s_5,s9_s_6,s9_s_7,s9_s_8,s9_s_9,by simp⟩
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(5,[]),(6,[]),(0,[(0,2,3),(1,2,3)]),(1,[(1,1,2),(2,4,3)]),(7,[]),(1,[(3,1,2)]),(0,[(1,2,3)]),(2,[]),(4,[]),(0,[(2,2,3)]),(0,[(3,2,3)]),(2,[(1,1,2)]),(9,[]),(2,[(1,1,2),(2,4,0)]),(0,[(0,2,3)]),(1,[(1,1,2)]),(1,[]),(0,[(1,2,3),(0,2,3),(3,5,4)]),(1,[(2,1,2)]),(1,[(0,1,2),(1,1,2),(3,4,5)]),(1,[(0,1,2),(1,1,2)]),(0,[]),(3,[]),(1,[(0,1,2),(1,1,2),(2,5,3)]),(0,[(1,2,3),(3,2,3)]),(0,[(1,2,3),(2,2,3)]),(1,[(0,1,2)]),(0,[(3,2,3),(1,4,0)]),(0,[(2,2,3),(1,4,0)]),(0,[(3,2,3),(1,4,1)]),(0,[(2,2,3),(1,4,1)]),(0,[(2,2,3),(3,2,3)]),(0,[(2,2,3),(3,4,0)]),(0,[(3,2,3),(3,4,0)]),(1,[(3,1,2),(3,4,0)]),(1,[(2,1,2),(3,4,0)]),(1,[(1,1,2),(0,1,2),(3,5,4),(3,6,0)]),(0,[(3,2,3),(0,2,3)]),(0,[(2,2,3),(0,2,3)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,4,5,6,7,8,9,10,11,12,17],[0,2,3,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,16,32,64,128,256,512,1024,2048,4096,131072]
def s9_QM : List Nat := [1,4,8,8192,16384,32768,65536,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 40 40 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,5,8,3,12,4,9,13,6,63,48,41,42,47],[50,51,7,14,43,45,46,52,59,60,61,18,20,21,40,44],[56,57,10,15,19,54,55,58,64,66,67,68,71,72,73,74],[23,32,49,53,62,69,76,77,78,82,83,11,24,33,34,65],[70,75,80,84,86,87,16,17,22,25,26,27,28,29,30,31],[79,81,85,88,89,35,36,37,38,39,90,91]]
def s9_d_3 : List (List Nat) := [[JE,KF,Jc,Jw],[JE,Ja,Kl,Jw],[JE,Ja,Qj,Jw]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 3 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[0x00000ff000000ff0,JE,Ja,Jc,Jm],[JE,K7,Ja,Jc,Jw],[JE,JL,Ja,Jc,Jw],[JE,JL,Ja,Jc,Jd],[JE,JL,Ja,Jc,Je],[JE,JL,Ja,Jc,Jm],[JE,Kc,Jc,Jd,Je],[JE,Kd,Jc,Jd,Je],[JE,Qc,Ja,Jc,Jw],[JE,0xaaaaa0aaaaaaa0aa,Jc,Jd,Je],[JE,0xaaaaaa0aaaaaaa0a,Jc,Jd,Je],[JE,Ja,Qf,Jd,Je],[JE,Ja,Qg,Jd,Je],[JE,Ja,0xcccceeeccccceeec,Jd,Je],[JE,Ja,JF,Jd,Je],[JE,Ja,JG,Jd,Je],[JE,Ja,KG,Jd,Je],[JE,Ja,Qi,Jd,Je],[JE,Ja,Qj,Jd,Je],[JL,KF,Jc,Jw,Jb],[JL,KF,Jc,Jd,Jb],[JL,KF,Jc,Je,Jb],[JL,KF,Jc,Jm,Jb],[JL,Kc,Jc,Jd,Jb],[JL,Kd,Jc,Je,Jb],[JL,Ja,Jc,Jm,Jb],[JL,Ja,JF,Je,Jb],[JL,Ja,JG,Jd,Jb],[JL,Ja,Kl,Jw,Jb],[JL,Ja,Kl,Jd,Jb],[JL,Ja,Kl,Je,Jb],[JL,Ja,Kl,Jm,Jb],[JL,0xaffaaffaaffaaffa,Jc,Jm,Jb],[KF,Jc,Jw,Jm,Jb],[Ja,Jc,Jw,Jm,Q5],[Ja,Jc,0xf00af00af00af00a,Jm,Jb],[Ja,Kl,Jw,Jm,Jb],[Ja,Qj,Jw,Jm,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 3) (nx := s9_x_3) (decHints s9_P 10 [0x3cc1f3b3b2b3c59b,15147]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 38 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[KO,JE,Ja,Jc,Jd,Je],[KO,JE,Ja,Jc,Jd,Jm],[KP,JE,Ja,Jc,Jd,Je],[KP,JE,Ja,Jc,Je,Jm],[0x0000aaa00000aaa0,JE,Ja,Jc,Jd,Je],[JE,K7,Ja,Jc,Jd,Je],[JE,K8,Ja,Jc,Jd,Je],[JE,Jv,Ja,Jc,Jd,Je],[JE,Jv,Ja,Jc,Jd,Jm],[JE,JW,Ja,Jc,Jd,Je],[JE,Jx,Ja,Jc,Jd,Je],[JE,Jx,Ja,Jc,Je,Jm],[JE,JR,Ja,Jc,Jd,Je],[JE,Qb,Ja,Jc,Jd,Je],[JE,Qc,Ja,Jc,Jd,Je],[JE,0xaaaa000aaaaa000a,Ja,Jc,Jd,Je],[JE,Ja,Jc,Jw,Jd,Je],[JE,Ja,Jc,Jw,Jd,Jm],[JE,Ja,Jc,Jw,Je,Jm],[JE,Ja,Jc,Jw,Jm],[K7,Ja,Jc,Jw,Jm,Jb],[Jv,Jx,Kc,Jc,Jd,Jb],[Jv,Jx,Kd,Jc,Je,Jb],[Jv,Jx,Ja,Jc,Jm,Jb],[Jv,Jx,Ja,JF,Je,Jb],[Jv,Jx,Ja,JG,Jd,Jb],[Jv,JL,Ja,Jc,Je,Jb],[Jv,Kc,Jc,Jd,Je,Jb],[Jv,Ja,JG,Jd,Je,Jb],[Jv,Ja,Qi,Jd,Je,Jb],[Jx,JL,Ja,Jc,Jd,Jb],[Jx,Kd,Jc,Jd,Je,Jb],[Jx,Ja,JF,Jd,Je,Jb],[Jx,Ja,KG,Jd,Je,Jb],[JL,Ja,Jc,Jw,Jm,Jb],[JL,Ja,Jc,Jw,Jb],[JL,Ja,Jc,Jd,Je,Jb],[JL,Ja,Jc,Jd,Jm,Jb],[JL,Ja,Jc,Jd,Jb],[JL,Ja,Jc,Je,Jm,Jb],[JL,Ja,Jc,Je,Jb],[JL,Ja,Jc,Jm,Jb],[Kc,Jc,Jd,Je,Jm,Jb],[Kd,Jc,Jd,Je,Jm,Jb],[Qc,Ja,Jc,Jw,Jm,Jb],[Ja,Jc,Jd,Je,Jm,Q5],[Ja,JF,Jd,Je,Jm,Jb],[Ja,JG,Jd,Je,Jm,Jb],[Ja,KG,Jd,Je,Jm,Jb],[Ja,Qi,Jd,Je,Jm,Jb],[Ja,Qj,Jd,Je,Jm,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 38) (nx := s9_x_4) (decHints s9_P 130 [0xcb7d8b576b5b8bdd,0x0fac4b8b2b978d57,0xcc6c5c10fbcbb8b1,0x2b1b10f3c54c9b1b,0xc0b2b0c4d60fab3b,0x18011cecdc1fcecd,0x32031cfc0b3801a0,0x13b0c2bd3d120320,0xeb39b0c7011c0ddb,0x1c50ffb14c0c1cad,0x01ab0c1c0c1d9d2d,0x0254d1b2cd4b02bb,0x6c9105c920bc91ac,838864]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_5 : 51 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[JE,Ja,Jc,Jd,Je],[JE,Ja,Jc,Jd,Je,Jm],[K7,Ja,Jc,Jd,Je,Jm,Jb],[K8,Jv,Ja,Jc,Jd,Je,Jb],[K8,Ja,Jc,Jd,Je,Jm,Jb],[Jv,Jx,Ja,Jc,Jd,Je,Jb],[Jv,Jx,Ja,Jc,Jd,Jb],[Jv,Jx,Ja,Jc,Je,Jb],[Jv,Qb,Ja,Jc,Jd,Je,Jb],[Jv,Kd,Jc,Jd,Je,Jb],[Jv,Ja,Jc,Jw,Je,Jb],[Jv,Ja,Jc,Jd,Je,Jm,Jb],[Jv,Ja,Jc,Jd,Jm,Jb],[Jv,Ja,JF,Jd,Je,Jb],[Jv,JS,Jc,Jd,Je,Jb],[JW,Jx,Ja,Jc,Jd,Je,Jb],[JW,Ja,Jc,Jd,Je,Jm,Jb],[Jx,JR,Ja,Jc,Jd,Je,Jb],[Jx,Kc,Jc,Jd,Je,Jb],[Jx,Ja,Jc,Jw,Jd,Jb],[Jx,Ja,Jc,Jd,Je,Jm,Jb],[Jx,Ja,Jc,Je,Jm,Jb],[Jx,Ja,JG,Jd,Je,Jb],[Jx,JT,Jc,Jd,Je,Jb],[0x50f050f050f050f0,Ja,Jc,Jd,Je,Jb],[0x5f005f005f005f00,Ja,Jc,Jd,Je,Jb],[JR,Ja,Jc,Jd,Je,Jm,Jb],[Kc,Jc,Jd,Je,Jb],[Qb,Ja,Jc,Jd,Je,Jm,Jb],[Kd,Jc,Jd,Je,Jb],[Qc,Ja,Jc,Jd,Je,Jm,Jb],[Ja,Jc,Jw,Jd,Je,Jm,Jb],[Ja,Jc,Jw,Jd,Jm,Jb],[Ja,Jc,Jw,Je,Jm,Jb],[Ja,Jc,Jw,Jm,Jb],[Ja,Jc,0xf050f050f050f050,Jd,Je,Jb],[Ja,Jc,Jd,0xf0faf0faf0faf0fa,Je,Jb],[Ja,Jc,Jd,0xf500f500f500f500,Je,Jb],[Ja,Jc,Jd,0xfaf0faf0faf0faf0,Je,Jb],[Ja,Jc,Jd,Je,0xff0aff0aff0aff0a,Jb],[Ja,Jc,Jd,Je,0xffa0ffa0ffa0ffa0,Jb],[Ja,JF,Jd,Je,Jb],[Ja,JG,Jd,Je,Jb],[Ja,KG,Jd,Je,Jb],[Ja,Qi,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 51) (nx := s9_x_5) (decHints s9_P 359 [0x3c3b7b7bc8b4c02f,0x4b5c7bb8d7d8bcb7,0x7ab8bac72b9b7b5b,0x4b6b5b6b1bdbcc6c,0x6ab0eb60571f311b,0xd1bdbb0106015d01,0xd50f0b20dfc3a2d1,0xf1ec0b240ffb36dd,0xd80686d0b8dc9d70,0x20ffd2b1f03439ca,0xd6e1f8520220f9d2,0xf524b6d0b22c90ff,0x9c02921bf0f0b2f0,0x30341fdc241f90f2,0x6021f1221f625d39,0xd2067d0306035d03,0x830fed1a1f0141a3,0xed6d1f2510130ffb,0x0f515b6d0b12ca0f,0xf1a08986be0f0b8e,0x910131f40f831fa0,0x211f13811f3615d1,0x1041608010301260,0x1cb02031781f0210,0x8d01013791f0fced,0xc80f067f1f01dfd2,0xddcd232c5c512bda,0x570f51f812c6c515,0xd2c5eb80f12ccc52,0x101010db561f60f4,0x360103010710130f,0x52030730320f3030,0x90da0f102d90f201,0x1f109093d81f2090,2777]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
def s9_x_6 := toC16 s9_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_6 : 45 = s9_d_6.length := rfl
def s9_d_7 : List (List Nat) := [[K8,Ja,Jc,Jd,Je,Jb],[Jv,Ja,Jc,Jd,Je,Jb],[JW,Ja,Jc,Jd,Je,Jb],[Jx,Ja,Jc,Jd,Je,Jb],[JR,Ja,Jc,Jd,Je,Jb],[Qb,Ja,Jc,Jd,Je,Jb],[Ja,Jc,Jw,Jd,Je,Jb],[Ja,Jc,Jd,Je,Jm,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_7 : LevelN true s9_T 7 s9_d_7 := levelStep_fast (nl := 45) (nx := s9_x_6) (decHints s9_P 188 [0x104040460fbd071f,0x7d3424ac30209b4c,0xb8c5b261f8d9cad0,0x7c9b1b39c7c7bcb6,0xc4bbbabcb6b5b29c,0x5c30404cd51f0407,0xc0cc14140b1010bc,0xcdb17bfbebed9daf,0xb1a00fbc16ca00f8,0xd000f4bbbabfbebd,0xc2040440f70f04af,0x404dcdd0a80f06ce,0x410101f01b0d1040,0x7c5b201f8c134101,0xb24d3d2d1d8cadb1,0x0d5c6ecb0f8cdb15,0xb0f7b603b6050f4c,0xfbebcb6b4d3d2d1d,0xb7bcb7c6b7bfbaeb,962]) s9_cfg s9_l_6 s9_n_6 rfl (by decide +kernel)
def s9_x_7 := toC16 s9_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_7 : 8 = s9_d_7.length := rfl
def s9_d_8 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_8 : LevelN true s9_T 8 s9_d_8 := levelStep_fast (nl := 8) (nx := s9_x_7) (decHints s9_P 14 [0x0f3cab3b44cc0f1b,0x0d0f9b2b4bbbc0fd]) s9_cfg s9_l_7 s9_n_7 rfl (by decide +kernel)
def s9_x_8 := toC16 s9_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_8 : 1 = s9_d_8.length := rfl
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 9 := lowSearch s9_B s9_l_8 (by decide +kernel)

def s10_T : Nat := 0x027e7e7e027e7e7e
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s10_B s3_B s3_L (by decide +kernel)
def s10_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨s10_s_0,by simp⟩
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,13,14,17,18,19,20,21,22,25],[0,7,8,15,16,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,16,32,64,512,1024,2048,4096,8192,16384,131072,262144,524288,1048576,2097152,4194304,33554432]
def s10_QM : List Nat := [1,128,256,32768,65536,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1]]
def s10_d_7 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [1]) s10_cfg (LevelN_nil true s10_T 6) rfl rfl (by decide +kernel)
def s10_x_7 := toC16 s10_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_7 : 1 = s10_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T : Nat := 0x3dfc3dfc3dfc3dfc
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨s11_s_0,by simp⟩
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,6,7,8,10,11,12,13],[0,1,9,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,64,128,256,1024,2048,4096,8192]
def s11_QM : List Nat := [1,2,512,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 11 5 32 (ofL [1162219258676257]) (ofL [36028797018963967]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1]]
def s11_d_5 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [1]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 0x007e007e007e007e
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (255,5,[0,1,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(255,5,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨s12_s_0,by simp⟩
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5,6],[0,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,4,8,16,32,64]
def s12_QM : List Nat := [1,128,256,512,1024,2048,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1023 6 10 1024 (ofL [1127000493261825]) (ofL [1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1]]
def s12_d_5 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [1]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 0x0aee0aee0aee0aee
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s13_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 255 8 8 256 (ofL [72340172838076673]) (ofL [1152921504606846975,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 0x006e7e7e006e7e7e
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (16711935,6,[4,0,1,2],false) := mkSlice (w := 0) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (255,5,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (65280,5,[0,1,2],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (15728640,3,[0,1],false) := mkSlice (w := 20) s14_B s5_B s5_L (by decide +kernel)
def s14_Z : List SliceD := [(16711935,6,[4,0,1,2],false),(4278255360,6,[0,1,2,4],false),(255,5,[0,1,2],false),(65280,5,[0,1,2],false),(858993459,4,[0,2,3,4],false),(1431655765,4,[1,2,3,4],false),(15728640,3,[0,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨s14_s_0,s14_s_1,s14_s_2,s14_s_3,s14_s_4,s14_s_5,s14_s_6,by simp⟩
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(4,[]),(3,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(2,[(2,0,1)]),(1,[(0,0,1),(1,0,1)]),(0,[(0,1,2),(1,1,2)]),(2,[(0,0,1)]),(1,[(3,0,1),(3,4,2)]),(0,[(3,1,2),(3,4,3)]),(1,[(2,0,1),(3,4,2)]),(0,[(2,1,2),(3,4,3)]),(1,[(1,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,9,10,11,12,13,14,17,18,19,21,22],[0,7,8,15,16,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,16,32,64,512,1024,2048,4096,8192,16384,131072,262144,524288,2097152,4194304]
def s14_QM : List Nat := [1,128,256,32768,65536,1048576,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 15 15 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,2,0,15,16,18,4,17,19,3,20,21,23,5,6,7],[8,9,22,24,28,10,11,12,13,14,25,26,27,29,30,31],[32,33,34,35]]
def s14_d_3 : List (List Nat) := [[0x9090909090909090,JU,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[Ji,JR,JU,Je,Jb],[Ku,Jl,JU,Je,Jb],[0x6666666666666666,JU,Jd,Je,Jb],[QN,JU,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 2 [52]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[0x1010101010101010,Ja,Jc,Jd,Je,Jb],[J7,Ku,Jc,Jd,Je,Jb],[Ji,Qs,Ja,Jd,Je,Jb],[Ji,JR,Ja,Jc,Je,Jb],[Ji,Ja,JU,Jd,Je,Jb],[Ku,Ja,Jl,Jc,Je,Jb],[Ku,Jc,JU,Jd,Je,Jb],[QN,Ja,Jc,Jd,Je,Jb],[Kb,JU,Jd,Je,Jb],[JR,Jc,JU,Jd,Je,Jb],[Ja,Qv,Jc,Jd,Je,Jb],[Ja,Qv,Jc,Je,Jb],[Ja,QR,Jc,Jd,Je,Jb],[Ja,Jl,JU,Jd,Je,Jb],[Ja,Jc,Qw,Jd,Je,Jb],[Ja,Jc,Qw,Je,Jb],[Ja,Jc,QY,Jd,Je,Jb],[Ja,Jc,0xe0e0e0e0e0e0e0e0,Jd,Je,Jb],[Ja,Jc,0xeaeaeaeaeaeaeaea,Jd,Je,Jb],[Ja,Jc,KG,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 25 [0xb5b5754143031298,0xbdb40abbb314b5b4,12]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 20 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[J7,Ja,Jc,Jd,Je,Jb],[Ji,Ja,Jc,Jd,Je,Jb],[Qs,Ja,Jc,Jd,Je,Jb],[Ku,Ja,Jc,Jd,Je,Jb],[Kb,Ja,Jc,Jd,Je,Jb],[JR,Ja,Jc,Jd,Je,Jb],[Ja,Jl,Jc,Jd,Je,Jb],[Ja,Jc,JU,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 20) (nx := s14_x_5) (decHints s14_P 95 [0x0103b3c2c020608c,0x12157821231c03b4,0x2b71012b0cfb1216,0x210a2040b2034c12,0x2017c06b1b106b7b,0x1a29b16c0520208b,0x9b00b8b101b10212,29718947272]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 8 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 8) (nx := s14_x_6) (decHints s14_P 13 [0x9420b952a737b81b]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_7 : 1 = s14_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 0x03ffff5c03ffff5c
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
def s15_Z : List SliceD := [(2863311530,7,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨s15_s_0,by simp⟩
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25],[0,1,5,7,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,64,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432]
def s15_QM : List Nat := [1,2,32,128,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1]]
def s15_d_7 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1]) s15_cfg (LevelN_nil true s15_T 6) rfl rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 1 = s15_d_7.length := rfl
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 0xeac2e8c0eac2e8c0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (2863311530,6,[3,1,2,4],false) := mkSlice (w := 1) s16_B s8_B s8_L (by decide +kernel)
def s16_Z : List SliceD := [(2863311530,6,[3,1,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨s16_s_0,by simp⟩
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[6,7,11,13,14,15,17,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,12,16,18,19,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,128,2048,8192,16384,32768,131072,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s16_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,65536,262144,524288,1048576,2097152,16777216,67108864,268435456]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1]]
def s16_d_6 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 1 = s16_d_6.length := rfl
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 0x02cefefe02cefefe
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (252641280,3,[0,1,3],false) := mkSlice (w := 16) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s17_B s2_B s2_L (by decide +kernel)
def s17_Z : List SliceD := [(252641280,3,[0,1,3],false),(855651072,3,[0,2,4],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨s17_s_0,s17_s_1,by simp⟩
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,22,23,25],[0,8,16,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,4194304,8388608,33554432]
def s17_QM : List Nat := [1,256,65536,1048576,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2]]
def s17_d_5 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 5 [65794]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 0x1ffe1ffe1ffe1ffe
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (21845,5,[1,2,3],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(21845,5,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨s18_s_0,by simp⟩
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12],[0,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096]
def s18_QM : List Nat := [1,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 12 4 16 (ofL [18764998447377]) (ofL [281474976710655]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1]]
def s18_d_5 : List (List Nat) := [[Ja,Jc,Jd,Je]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 1 = s18_d_5.length := rfl
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def stop_T : Nat := 0x14143f3f17543ffc
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (12297829382473034410,9,[3,5,1,2,4],false) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[3,5,1,2,0],false) := mkSlice (w := 16) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (4294967295,8,[3,1,2,0,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (71777214294589695,8,[1,2,5,0,4],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (6148914691236517205,8,[4,3,5,1,2],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (18374966859414961920,7,[4,1,2,0,5],true) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2863311530,7,[3,1,2,4],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294901760,7,[3,1,2,0],false) := mkSlice (w := 16) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (6148820867675914240,7,[3,5,1,2],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085102592571150095,6,[3,1,5,0,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,6,[3,2,5,0,4],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (93823560602965,6,[3,5,1,2],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (18374686483949813760,6,[0,1,2,5],true) := mkSlice (w := 24) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (21845,5,[1,2,3],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (43690,5,[1,2,3],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (1431633920,5,[1,2,3],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (365072220245,5,[1,2,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (730144440490,5,[1,2,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[2,5,0,4],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (2852170240,4,[1,2,4],true) := mkSlice (w := 9) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (4278190080,4,[0,1,2],true) := mkSlice (w := 24) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (168430090,3,[3,1,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (252641280,3,[3,1,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (572662306,3,[3,2,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (858980352,3,[3,2,0],false) := mkSlice (w := 16) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (72340172838076673,3,[3,5,4],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (144680345676153346,3,[3,5,4],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (1080863910820577280,3,[0,5,1],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (3674937296789962752,3,[0,5,2],true) := mkSlice (w := 24) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (23925373020405760,3,[1,2],false) := mkSlice (w := 48) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (6124895493223874560,3,[1,2],false) := mkSlice (w := 56) stop_B s5_B s5_L (by decide +kernel)
def stop_Z : List SliceD := [(12297829382473034410,9,[3,5,1,2,4],false),(18446462603027742720,9,[3,5,1,2,0],false),(4294967295,8,[3,1,2,0,4],false),(71777214294589695,8,[1,2,5,0,4],false),(6148914691236517205,8,[4,3,5,1,2],false),(18374966859414961920,7,[4,1,2,0,5],true),(2863311530,7,[3,1,2,4],false),(4294901760,7,[3,1,2,0],false),(6148820867675914240,7,[3,5,1,2],false),(1085102592571150095,6,[3,1,5,0,4],false),(3689348814741910323,6,[3,2,5,0,4],false),(93823560602965,6,[3,5,1,2],false),(18374686483949813760,6,[0,1,2,5],true),(21845,5,[1,2,3],false),(43690,5,[1,2,3],false),(1431633920,5,[1,2,3],false),(365072220245,5,[1,2,5],false),(730144440490,5,[1,2,5],false),(4222189076152335,4,[1,5,0,4],false),(14355442858917939,4,[2,5,0,4],false),(2852170240,4,[1,2,4],true),(4278190080,4,[0,1,2],true),(168430090,3,[3,1,4],false),(252641280,3,[3,1,0],false),(572662306,3,[3,2,4],false),(858980352,3,[3,2,0],false),(72340172838076673,3,[3,5,4],false),(144680345676153346,3,[3,5,4],false),(1080863910820577280,3,[0,5,1],true),(3674937296789962752,3,[0,5,2],true),(23925373020405760,3,[1,2],false),(6124895493223874560,3,[1,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨stop_s_0,stop_s_1,stop_s_2,stop_s_3,stop_s_4,stop_s_5,stop_s_6,stop_s_7,stop_s_8,stop_s_9,stop_s_10,stop_s_11,stop_s_12,stop_s_13,stop_s_14,stop_s_15,stop_s_16,stop_s_17,stop_s_18,stop_s_19,stop_s_20,stop_s_21,stop_s_22,stop_s_23,stop_s_24,stop_s_25,stop_s_26,stop_s_27,stop_s_28,stop_s_29,stop_s_30,stop_s_31,by simp⟩
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(31,[]),(27,[]),(25,[]),(28,[]),(22,[]),(14,[]),(29,[]),(12,[]),(20,[]),(3,[(1,0,1)]),(13,[(1,0,1)]),(9,[]),(5,[(1,1,2)]),(30,[]),(10,[]),(26,[]),(7,[(3,1,2)]),(19,[]),(7,[(2,1,2)]),(2,[(1,1,2)]),(24,[]),(6,[]),(18,[]),(1,[(0,2,3),(1,2,3)]),(16,[(0,0,1),(1,0,1)]),(2,[(0,1,2),(1,1,2)]),(0,[(0,2,3),(1,2,3)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(23,[]),(3,[(3,0,1)]),(3,[(2,0,1)]),(3,[]),(2,[(2,1,2),(3,5,0)]),(2,[(3,1,2),(3,5,0)]),(2,[(0,1,2),(1,1,2),(3,5,6)]),(2,[(0,1,2)]),(8,[]),(16,[(1,0,1)]),(0,[(1,2,3),(1,5,1),(1,0,1)]),(3,[(1,0,1),(3,5,2)]),(0,[(3,2,3),(1,5,1)]),(0,[(2,2,3),(1,5,1)]),(3,[(0,0,1),(1,0,1)]),(13,[(3,0,1),(3,3,2)]),(13,[(2,0,1),(3,3,2)]),(3,[(0,0,1),(1,0,1),(3,5,6)]),(3,[(0,0,1)]),(2,[(1,1,2),(0,1,2),(3,6,5),(3,7,0)]),(2,[(0,1,2),(1,1,2),(0,6,3)]),(3,[(3,1,2)]),(3,[(3,0,2)]),(3,[(3,1,2),(1,0,1)]),(3,[(3,0,2),(1,0,1)]),(1,[(0,2,3),(1,2,3),(0,6,4)]),(1,[(1,0,1),(1,2,3),(3,6,5)]),(1,[(1,2,3)]),(3,[(3,0,1),(3,5,2)]),(3,[(2,0,1),(3,5,2)]),(4,[(1,3,4)]),(21,[]),(7,[]),(1,[(2,2,3),(3,2,3)]),(1,[(3,2,3)]),(1,[(2,2,3)]),(1,[(0,2,3)]),(0,[(2,0,1),(1,2,3)]),(4,[(2,3,4)]),(4,[(3,3,4)]),(1,[(2,0,1),(0,2,3),(1,2,3)]),(1,[(3,2,3),(1,5,1)]),(1,[(2,2,3),(1,5,1)]),(2,[(1,1,2),(0,5,0)]),(2,[(0,0,2),(1,1,2)]),(2,[(0,0,1),(1,1,2)]),(2,[(0,0,1),(1,5,2)]),(2,[(0,0,2),(1,5,1)]),(3,[(1,0,1),(0,0,1),(3,6,2)]),(4,[(0,3,4),(1,3,4),(1,1,2)]),(1,[]),(2,[(0,0,1)]),(2,[(0,0,2)]),(1,[(1,2,3),(1,0,1),(2,6,3)]),(2,[(2,0,1),(0,0,2),(1,1,2)]),(1,[(1,2,3),(1,0,1),(2,6,2)]),(2,[(2,0,2),(0,0,1),(1,1,2)]),(2,[(1,1,2),(3,5,0)]),(4,[(0,3,4)]),(3,[(3,0,2),(1,5,1)]),(3,[(3,1,2),(1,5,0)]),(3,[(3,1,2),(3,0,1)]),(3,[(2,0,1),(3,0,2)]),(1,[(1,2,3),(1,0,1)]),(1,[(3,2,3),(1,2,3)]),(1,[(2,2,3),(1,2,3)]),(4,[(2,3,4),(1,1,2)]),(4,[(3,3,4),(1,1,2)]),(1,[(0,2,3),(1,2,3),(1,0,1)]),(1,[(0,2,3),(1,2,3),(1,6,1),(1,0,1)]),(1,[(0,2,3),(1,2,3),(1,6,1)]),(2,[(2,0,1),(0,0,2)]),(2,[(2,0,2),(0,0,1)]),(1,[(3,2,3),(1,5,0)]),(1,[(2,2,3),(1,5,0)]),(0,[(1,0,1),(1,2,3),(3,6,5)]),(2,[(2,0,2),(1,1,2)]),(2,[(2,0,1),(1,1,2)]),(4,[(2,1,2),(2,3,4)]),(4,[(2,1,2),(3,3,4)]),(0,[(1,2,3),(1,5,1)]),(1,[(0,2,3),(1,0,1)]),(0,[(1,2,3),(1,0,1),(0,2,3),(1,5,1),(3,7,8)]),(0,[(1,2,3),(0,2,3),(1,5,1),(3,6,7)]),(3,[(1,0,1),(0,0,1),(3,6,5),(3,7,2)]),(0,[(1,2,3),(0,2,3),(1,5,1),(1,0,1)]),(1,[(0,2,3),(1,2,3),(3,5,6),(0,6,4)]),(0,[(1,2,3),(0,2,3),(3,6,5)]),(1,[(1,0,1),(0,5,3),(1,2,6)]),(1,[(1,0,1),(0,5,2),(1,6,3)]),(2,[(2,0,1)]),(1,[(3,2,3),(1,0,1),(3,5,6)]),(1,[(3,2,3),(3,5,0)]),(2,[(2,0,2)]),(1,[(2,2,3),(1,0,1),(3,5,6)]),(1,[(2,2,3),(3,2,3),(1,6,1)]),(1,[(3,2,3),(2,2,3),(1,6,1)]),(1,[(2,2,3),(3,5,0)]),(1,[(1,0,1),(1,2,3),(0,6,5)]),(1,[(1,2,3),(1,0,1),(0,6,3)]),(1,[(1,2,3),(1,0,1),(2,6,2),(0,6,3)]),(1,[(1,2,3),(1,0,1),(2,6,3),(0,6,2)]),(1,[(1,2,3),(1,0,1),(0,6,2)]),(0,[(1,2,3),(1,5,1),(0,4,6)]),(0,[(1,2,3),(1,0,1),(1,5,1),(0,4,7)]),(1,[(2,0,1),(0,2,3)]),(0,[(0,2,3),(1,2,3),(1,6,1),(0,4,7)]),(0,[(0,2,3),(1,2,3),(1,0,1),(1,6,1),(0,4,8)]),(1,[(1,2,3),(0,2,3),(3,6,5),(1,0,1),(3,7,8)]),(1,[(0,2,3),(1,0,1),(1,2,3),(3,5,7)]),(0,[(1,2,3),(0,2,3),(1,5,1)]),(4,[(0,3,4),(1,3,4)]),(17,[]),(15,[]),(1,[(3,1,3),(1,5,2)]),(3,[(3,1,2),(0,0,2)]),(3,[(0,0,2)]),(1,[(1,1,3),(0,5,2)]),(1,[(3,1,2),(1,5,3)]),(3,[(3,0,2),(0,1,2)]),(3,[(0,1,2)]),(1,[(1,1,2),(0,5,3)]),(1,[(1,1,2),(3,2,3),(1,0,1),(3,6,7)]),(1,[(3,2,3),(3,5,0),(3,5,1)]),(1,[(1,1,3),(2,2,3),(1,0,1),(3,6,7)]),(1,[(3,2,3),(2,2,3),(1,6,5)]),(1,[(2,2,3),(3,5,0),(3,5,1)]),(0,[(1,2,3),(1,0,1),(2,6,3)]),(0,[(1,2,3),(1,0,1),(2,6,2)]),(1,[(1,2,3),(1,5,1),(1,0,1)]),(1,[(1,2,3),(1,5,1)]),(1,[(1,2,3),(1,5,0)]),(1,[(1,2,3),(1,1,3),(1,0,1)]),(3,[(3,1,2),(0,0,2),(1,0,1)]),(1,[(1,2,3),(1,1,3)]),(1,[(1,2,3),(1,0,3),(2,6,2)]),(1,[(1,2,3),(1,0,3)]),(1,[(1,2,3),(1,1,2),(1,0,1)]),(3,[(3,0,2),(0,1,2),(1,0,1)]),(1,[(1,2,3),(1,1,2)]),(1,[(1,2,3),(1,0,2),(2,6,3)]),(1,[(1,2,3),(1,0,2)]),(11,[(3,2,3)]),(11,[(3,2,3),(1,0,1)]),(11,[(2,2,3)]),(11,[(2,2,3),(1,0,1)]),(0,[(1,2,3),(1,0,1)]),(3,[(0,0,1),(3,5,2)]),(4,[(0,3,4),(1,1,2)]),(0,[(1,2,3),(1,0,1),(0,2,3),(3,7,6)]),(1,[(1,2,3),(1,0,1),(0,2,3),(1,5,1),(3,7,8)]),(1,[(1,2,3),(0,2,3),(1,5,1),(3,6,7)]),(0,[(2,0,1),(1,2,3),(0,2,3),(3,7,6)]),(0,[(1,2,3),(0,2,3),(3,6,5),(1,0,1),(3,7,8)]),(1,[(0,2,3),(1,2,3),(3,5,6),(1,7,1)]),(1,[(3,2,3),(0,2,3)]),(0,[(0,2,3),(1,2,3),(1,0,1)]),(1,[(2,2,3),(0,2,3)]),(2,[(2,0,2),(3,1,2)]),(2,[(2,0,2),(1,5,1)]),(2,[(2,1,2),(2,0,1)]),(2,[(2,0,1),(1,5,2)]),(1,[(2,0,1),(1,2,3)]),(0,[(1,0,1),(1,2,3),(0,6,5)]),(0,[(1,2,3),(1,0,1),(0,6,3)]),(0,[(1,2,3),(1,0,1),(2,6,2),(0,6,3)]),(0,[(1,2,3),(1,0,1),(2,6,3),(0,6,2)]),(0,[(1,2,3),(1,0,1),(0,6,2)]),(1,[(1,2,3),(1,5,1),(0,4,6)]),(0,[(1,2,3),(2,5,1)]),(3,[(0,0,2),(1,0,1)]),(0,[(1,2,3),(1,0,3),(2,6,2)]),(0,[(1,0,1),(2,5,3),(1,1,3),(1,7,2)]),(0,[(1,0,1),(0,5,3),(1,1,3),(1,7,2)]),(0,[(1,0,1),(2,5,2),(1,1,3),(1,7,2)]),(0,[(1,0,1),(2,5,2),(0,5,3),(1,1,3),(1,8,2)]),(0,[(1,0,1),(0,5,2),(1,1,3),(1,7,2)]),(0,[(1,0,1),(2,5,3),(0,5,2),(1,1,3),(1,8,2)]),(3,[(0,1,2),(1,0,1)]),(0,[(1,2,3),(1,0,2),(2,6,3)]),(4,[(2,1,2),(3,3,4),(1,5,6)]),(1,[(1,2,3),(3,2,3),(1,6,1)]),(1,[(1,2,3),(3,2,3),(1,6,0)]),(4,[(2,1,2),(2,3,4),(1,5,6)]),(1,[(1,2,3),(2,2,3),(1,6,1)]),(1,[(1,2,3),(2,2,3),(1,6,0)]),(0,[(1,2,3),(1,1,3),(1,0,1)]),(0,[(1,2,3),(1,1,3)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,2,3),(1,1,2),(1,0,1)]),(0,[(1,2,3),(3,5,1)]),(0,[(1,2,3),(1,1,2)]),(0,[(1,2,3),(3,5,0)]),(0,[(1,2,3),(1,5,0)]),(0,[(1,2,3),(1,0,2)]),(1,[(3,2,3),(1,2,3),(0,6,4)]),(0,[(3,2,3),(1,2,3)]),(1,[(2,2,3),(1,2,3),(0,6,4)]),(0,[(2,2,3),(1,2,3)]),(1,[(1,2,3),(0,5,4)]),(0,[(1,2,3)]),(4,[(2,1,2),(0,3,4)]),(11,[(0,2,3)]),(11,[(0,2,3),(1,0,1)]),(0,[(0,2,3),(1,2,3),(1,0,3)]),(0,[(0,2,3),(1,2,3),(1,0,2)]),(2,[(1,1,2),(0,1,2),(3,6,0)]),(1,[(0,2,3),(1,2,3),(2,6,1)]),(0,[(0,2,3),(1,2,3),(2,6,1)]),(2,[(0,1,2),(1,1,2),(0,6,4)]),(0,[(1,0,1),(0,2,3),(3,6,5),(1,1,3),(1,8,2)]),(1,[(1,2,3),(0,2,3),(1,5,1),(3,6,7),(1,0,1),(3,8,9)]),(0,[(0,2,3),(1,1,3),(1,6,2),(3,5,7),(1,0,1),(3,8,9)]),(1,[(0,2,3),(1,2,3),(1,6,1),(0,4,7)]),(0,[(1,2,3),(0,2,3),(1,5,0),(3,6,7)]),(0,[(0,2,3),(1,2,3),(1,6,0)]),(0,[(0,2,3),(1,2,3),(3,5,6),(1,7,1),(2,0,8)]),(0,[(0,2,3),(1,2,3),(3,5,6),(1,7,1),(1,0,8)]),(1,[(2,0,1),(0,2,3),(1,2,3),(3,6,7)]),(0,[(1,2,3),(1,0,1),(0,2,3),(3,7,5)]),(0,[(0,2,3),(1,2,3),(3,5,6),(1,7,1)]),(1,[(0,2,3),(1,2,3),(1,0,1),(0,6,4)]),(0,[(0,2,3),(1,2,3),(3,6,0)]),(0,[(1,0,1),(1,2,3),(3,6,1)]),(0,[(0,2,3),(1,2,3),(1,5,0)]),(0,[(2,0,1),(0,2,3),(1,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,6,7,8,9,10,11,12,13,18,20,22,24,25,26,28,32,33,34,35,36,37,40,41,42,43,44,45,50,52,58,60],[0,1,14,15,16,17,19,21,23,27,29,30,31,38,39,46,47,48,49,51,53,54,55,56,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,64,128,256,512,1024,2048,4096,8192,262144,1048576,4194304,16777216,33554432,67108864,268435456,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,1125899906842624,4503599627370496,288230376151711744,1152921504606846976]
def stop_QM : List Nat := [1,2,16384,32768,65536,131072,524288,2097152,8388608,134217728,536870912,1073741824,2147483648,274877906944,549755813888,70368744177664,140737488355328,281474976710656,562949953421312,2251799813685248,9007199254740992,18014398509481984,36028797018963968,72057594037927936,144115188075855872,576460752303423488,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 254 254 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,1,3,2,4,6,8,13,7,11,12,9,14,17,20,5],[16,18,15,10,22,19,28,25,30,29,32,34,60,24,35,33],[23,31,21,27,42,46,37,39,45,26,262,284,297,305,267,40],[41,263,266,268,49,50,56,115,264,270,271,273,295,299,303,308],[323,336,57,254,280,282,283,300,301,320,349,369,51,52,255,261],[265,269,290,298,304,318,331,333,346,359,256,257,259,260,277,281],[285,288,289,294,307,311,317,319,328,372,36,53,272,293,309,322],[348,350,356,396,409,411,432,457,468,483,486,491,43,44,48,61],[79,85,276,278,279,286,287,310,327,330,337,340,344,345,351,357],[358,360,365,373,376,407,408,410,455,459,467,469,38,59,66,67],[91,258,274,275,291,296,314,315,332,335,339,342,366,374,377,431],[436,461,475,488,47,55,64,71,73,74,75,80,292,306,312,313],[316,324,325,326,334,341,343,347,363,364,367,368,371,375,378,387],[392,393,416,418,420,422,426,428,439,463,465,466,470,474,62,63],[69,70,72,86,92,93,118,321,329,338,354,361,362,381,382,385],[388,391,398,400,402,404,405,406,415,417,425,429,430,437,447,453],[454,458,462,471,473,478,482,495,557,76,82]]
def stop_d_3 : List (List Nat) := [[JI,QL,Ja,Jb],[Ja,JN,Jg,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 2 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[JI,QJ,Ja,Jb,Jf],[JI,Ja,Kv,Jb,Jq],[Jz,Ja,Kw,Jg,Jb],[Jz,Ja,JJ,Jg,Jb],[QE,Js,Ja,Jg,Jb],[Jr,QI,Ja,Jg,Jb],[Jr,Ja,Jt,Jg,JD],[0x2828282828aa28aa,JN,Jg,Jb,Jf],[JA,Ja,Ky,Jg,Jb],[JA,Ja,JK,Jg,Jb],[Js,Ja,Ju,Jg,JD],[Jk,Ja,Jl,JD,Jh],[Jk,Ja,Jc,JD,Jh],[Jk,Ja,Jd,JD,Jh],[Jk,Ja,Jg,JD,Jh],[J9,Jp,Jl,Jb,Jf],[J9,Ja,Jl,Jb,JH],[J9,Ja,Jc,Jb,JH],[J9,Ja,Jd,Jb,JH],[J9,Ja,Jg,Jb,JH],[0x3f3f3f3f3c0c3c0c,Ja,Jg,Jb,Jh],[0x3f3f3f3f3c303c30,Ja,Jg,Jb,Jh],[JM,Jp,Jg,Jb,Jh],[JM,Ke,Jg,Jb,Jh],[JM,Ja,QS,Jg,Jb],[JM,Ja,Jc,JJ,Jb],[JM,Ja,Jd,JK,Jb],[JM,Ja,Jg,JD,Jh],[JM,Ja,Jg,Jb,K6],[JM,Ja,Jg,Jb,Jh],[JM,Ja,Jg,Jb,KA],[QL,Ja,Jg,Jb,Jh],[Ka,Ja,JQ,Jb,Jq],[Ka,Ja,Jg,JD,Jh],[Jp,JN,Jg,Jb,Jf],[Ja,Kv,Jg,JD,Jh],[Ja,Jl,JN,Jb,JH],[Ja,Jl,JN,Jb,Jq],[Ja,KY,Jg,JD,Jh],[Ja,KZ,Jg,JD,Jh],[Ja,QS,Jg,Jb,Jq],[Ja,JN,Jc,Jb,JC],[Ja,JN,Jc,Jb,JH],[Ja,JN,Jc,Jb,Jo],[Ja,JN,Jc,Jb,Jq],[Ja,JN,Jd,Jb,JB],[Ja,JN,Jd,Jb,JH],[Ja,JN,Jd,Jb,Jn],[Ja,JN,Jd,Jb,Jq],[Ja,JN,Jg,Jb,Jf],[Ja,JN,Jg,Jb,JH],[Ja,JN,Jg,Jb,JV],[Ja,JN,Jg,Jb,Jn],[Ja,JN,Jg,Jb,Jo],[Ja,JN,Jg,Jb,Jq],[Ja,Jc,JK,Jg,JD],[Ja,JJ,Jd,Jg,JD]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 2) (nx := stop_x_3) (decHints stop_P 8 [0x0df80f31f080ff1f,214746324751]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 57 = stop_d_4.length := rfl
def stop_d_5 : List (List Nat) := [[KM,Jk,Ja,Jl,Jb,JH],[KM,Jk,Ja,Jc,Jb,JH],[KM,Jk,Ja,Jd,Jb,JH],[KM,Jk,Ja,Jg,Jb,JH],[KM,Ja,Jl,Jg,Jb,JH],[KB,Jk,Ja,Jc,Jb,JC],[KC,Jk,Ja,Jd,Jb,JB],[Jy,Jk,Jp,Jl,Jb,Jf],[Jy,Jk,Jp,Jc,Jb,Jf],[Jy,Jk,Jp,Jd,Jb,Jf],[Jy,Jk,Jp,Jg,Jb,Jf],[Jy,Jk,Ja,Jl,Jb,JH],[Jy,Jk,Ja,Jc,Jb,JC],[Jy,Jk,Ja,Jc,Jb,JH],[Jy,Jk,Ja,Jd,Jb,JB],[Jy,Jk,Ja,Jd,Jb,JH],[Jy,Jk,Ja,Jg,Jb,Jf],[Jy,Jk,Ja,Jg,Jb,JH],[Jy,Ja,Jl,Jg,Jb,JH],[KD,Jk,Ja,Jd,Jb,Jf],[KE,Jk,Ja,Jc,Jb,Jf],[KN,Jk,Ja,Jl,Jb,Jf],[KN,Jk,Ja,Jc,Jb,Jf],[KN,Jk,Ja,Jd,Jb,Jf],[KN,Jk,Ja,Jg,Jb,Jf],[KN,Ja,Jl,Jg,Jb,Jf],[JI,Ja,Kv,Jg,Jb,Jf],[JI,Ja,Jl,Jb,Jq,Jh],[JI,Ja,Jt,Jd,Jb,Jn],[JI,Ja,Jt,Jd,Jb,Jq],[JI,Ja,Jc,Ju,Jb,Jo],[JI,Ja,Jc,Ju,Jb,Jq],[JI,Ja,Jc,Jd,JD,Jh],[JI,Ja,Jc,JK,Jb,Jo],[JI,Ja,JJ,Jd,Jb,Jn],[Jj,Jr,Ja,Jt,Jb,Jo],[Jj,Kk,Ja,Jc,Jb,JC],[Jj,JA,Ja,Jd,JK,Jb],[Jj,JA,Ja,Jd,Jb,KL],[Jj,JA,Ja,Jd,Jb,JX],[Jj,JA,Ja,Jg,Jb,Jh],[Jj,Js,Ja,Ju,Jb,Jo],[Jj,JM,Ja,Jd,Jb,Jh],[Jj,Ja,JN,Jd,Jb,Jf],[Jj,Ja,Jc,JJ,Jb,JC],[Jj,Ja,Jc,JJ,Jb,Jo],[Jj,Ja,Jc,Jd,JD,JX],[Jj,Ja,Jc,Jg,JD,Jh],[Jj,Ja,0xcfcfcfcfc300c300,Jd,Jb,Jf],[Jj,Ja,JJ,Jd,Jb,JB],[Jj,Ja,JJ,Jd,Jb,Jn],[Jj,Ja,JJ,Jg,Jb,Jf],[Jj,Ja,QX,Jd,Jb,JB],[J6,Jr,Ja,Jc,Jb,Jo],[J6,Js,Ja,Ju,Jb,Jo],[J6,Js,Ja,Jd,Jb,Kt],[0x0c0c0c0ccf0ccf0c,Ja,Jc,Jd,Jb,JC],[Kj,Ji,Ja,Jd,Jb,JB],[Kj,Jk,Ja,Jd,Jb,Jf],[Kj,Ja,Jc,Jd,Jb,JC],[Jz,Jr,Ja,Jt,Jd,Jb],[Jz,Ji,Ja,Jc,JJ,Jb],[Jz,Ji,Ja,Jc,Jb,KK],[Jz,Ji,Ja,Jc,Jb,JY],[Jz,Ji,Ja,Jg,Jb,Jh],[Jz,JA,Ja,Jg,Jb,Jh],[Jz,Js,Ja,Ju,Jd,Jb],[Jz,Js,Ja,Jd,Ky,Jb],[Jz,Js,Ja,Jg,Jb,Jh],[Jz,Jp,Jc,Jg,Jb,Jh],[Jz,Ke,Jc,Jg,Jb,Jh],[Jz,Ja,Jc,JJ,Jd,Jb],[Jz,Ja,Jc,Jg,JD,Jh],[KU,Jr,Ja,Jc,Jd,Jb],[KU,Js,Ja,Ju,Jd,Jb],[QE,Ja,Jc,Jg,Jb,Jh],[Jr,Ji,Ja,Jt,Jb,Jn],[Jr,J8,Ja,Jt,Jb,Jn],[Jr,J8,Ja,Jc,Jb,Ks],[Jr,JA,Ja,Jt,Jc,Jb],[Jr,JA,Ja,Jc,Kw,Jb],[Jr,JA,Ja,Jg,Jb,Jh],[Jr,KX,Ja,Jt,Jc,Jb],[Jr,Jp,Jt,Jg,Jb,Jf],[Jr,Ja,Jt,J3,Jb,Jn],[Jr,Ja,Jt,Jg,Jb,Ks],[Jr,Ja,Jt,Jg,Jb,Jn],[Jr,Ja,Jt,Jg,Jb,Jo],[Jr,Ja,Jt,Jg,Jb,Jq],[Jr,Ja,Jc,JK,Jb,Jo],[Jr,Ja,Jc,JQ,Jb,Jo],[Jr,Ja,Jc,JQ,Jb,Jq],[Jr,Ja,Jc,J3,Jb,Ks],[Jr,Ja,Jc,Jg,JD,Jh],[Ji,Js,Ja,Ju,Jb,Jn],[Ji,JM,Ja,Jc,Jb,Jh],[Ji,Ja,JN,Jc,Jb,Jf],[Ji,Ja,Jc,Jd,JD,JY],[Ji,Ja,Jc,0xf3f3f3f3c300c300,Jb,Jf],[Ji,Ja,Jc,JK,Jb,JC],[Ji,Ja,Jc,JK,Jb,Jo],[Ji,Ja,Jc,Q2,Jb,JC],[Ji,Ja,Jd,JK,Jb,JB],[Ji,Ja,Jd,JK,Jb,Jn],[Ji,Ja,Jd,Jg,JD,Jh],[Ji,Ja,JK,Jg,Jb,Jf],[J8,Js,Ja,Jd,Jb,Jn],[0x30303030f330f330,Ja,Jc,Jd,Jb,JB],[Kk,Jk,Ja,Jc,Jb,Jf],[Kk,Ja,Jc,Jd,Jb,JB],[JA,Js,Ja,Jc,Ju,Jb],[JA,Jp,Jd,Jg,Jb,Jh],[JA,Ke,Jd,Jg,Jb,Jh],[JA,Ja,Jc,Jd,JK,Jb],[JA,Ja,Jd,Jg,JD,Jh],[KX,Js,Ja,Jc,Jd,Jb],[QI,Ja,Jd,Jg,Jb,Jh],[Js,Jp,Ju,Jg,Jb,Jf],[Js,Ja,JJ,Jd,Jb,Jn],[Js,Ja,Ju,J2,Jb,Jo],[Js,Ja,Ju,Jg,Jb,Jn],[Js,Ja,Ju,Jg,Jb,Kt],[Js,Ja,Ju,Jg,Jb,Jo],[Js,Ja,Ju,Jg,Jb,Jq],[Js,Ja,Jd,JQ,Jb,Jn],[Js,Ja,Jd,JQ,Jb,Jq],[Js,Ja,Jd,J2,Jb,Kt],[Js,Ja,Jd,Jg,JD,Jh],[0x3c3c3c3c3c003c00,Ja,Jg,Jb,Jf,Jh],[0x3c3c3c3c3c0c3c0c,Ja,Jg,Jb,Jf,Jh],[0x3c3c3c3c3c303c30,Ja,Jg,Jb,Jf,Jh],[Jk,J9,Ja,Jl,Jb,Jf],[Jk,J9,Ja,Jc,Jb,Jf],[Jk,J9,Ja,Jd,Jb,Jf],[Jk,J9,Ja,Jg,Jb,Jf],[Jk,Jp,Jl,Jb,Jf,Jh],[Jk,Jp,Jc,Jb,Jf,Jh],[Jk,Jp,Jd,Jb,Jf,Jh],[Jk,Jp,Jg,Jb,Jf,Jh],[Jk,Ja,Jl,JN,Jb,Jf],[Jk,Ja,Jl,Je,JD,Jf],[Jk,Ja,Jl,Jb,Jf,K6],[Jk,Ja,Jl,Jb,JH,Jh],[Jk,Ja,Jl,Jb,JH,KA],[Jk,Ja,Jl,Jb,Jq,Jh],[Jk,Ja,JN,Jc,Jb,Jf],[Jk,Ja,JN,Jd,Jb,Jf],[Jk,Ja,JN,Jg,Jb,Jf],[Jk,Ja,Jc,JJ,Jb,Jf],[Jk,Ja,Jc,Je,JD,Jf],[Jk,Ja,Jc,Jb,Jf,K6],[Jk,Ja,Jc,Jb,Jf,KK],[Jk,Ja,Jc,Jb,JC,Jh],[Jk,Ja,Jc,Jb,JC,JY],[Jk,Ja,Jc,Jb,JH,Jh],[Jk,Ja,Jc,Jb,JH,KA],[Jk,Ja,Jc,Jb,Jo,Jh],[Jk,Ja,Jc,Jb,Jq,Jh],[Jk,Ja,Jd,JK,Jb,Jf],[Jk,Ja,Jd,Je,JD,Jf],[Jk,Ja,Jd,Jb,Jf,K6],[Jk,Ja,Jd,Jb,Jf,KL],[Jk,Ja,Jd,Jb,JB,Jh],[Jk,Ja,Jd,Jb,JB,JX],[Jk,Ja,Jd,Jb,JH,Jh],[Jk,Ja,Jd,Jb,JH,KA],[Jk,Ja,Jd,Jb,Jn,Jh],[Jk,Ja,Jd,Jb,Jq,Jh],[Jk,Ja,Jg,Je,JD,Jf],[Jk,Ja,Jg,Jb,Jf,K6],[Jk,Ja,Jg,Jb,Jf,Jh],[Jk,Ja,Jg,Jb,Jf,KA],[Jk,Ja,Jg,Jb,JH,Jh],[Jk,Ja,Jg,Jb,JH,KA],[Jk,Ja,Jg,Jb,JV,Jh],[Jk,Ja,Jg,Jb,Jn,Jh],[Jk,Ja,Jg,Jb,Jo,Jh],[Jk,Ja,Jg,Jb,Jq,Jh],[QJ,Ja,Jg,Jb,Jf,Jh],[J9,Ja,Jl,Jg,Jb,Jf],[QK,Jp,Jg,Je,Jb,Jf],[JM,Jp,Jg,Je,Jb,Jf],[JM,Ke,Jg,Je,Jb,Jf],[JM,Ja,0xc000c000c300c300,Jg,Jb,Jf],[JM,Ja,Jl,Jg,Jb,Jh],[JM,Ja,Jc,Jd,Jb,Jh],[JM,Ja,Jc,Jg,Jb,Jh],[JM,Ja,Jd,Jg,Jb,Jh],[JM,Ja,Jg,Je,JD,Jf],[JM,Ja,Jg,Je,Jb,Jf],[JM,Ja,Jg,Je,Jb,JH],[JM,Ja,Jg,Je,Jb,Jh],[JM,Ja,Jg,0xff3fff3fff3cff3c,Jb,Jf],[JM,Ja,Jg,Jb,Jq,Jh],[JM,Ja,Jg,Jb,Jh],[Ka,Jp,Jg,Je,Jb,Jf],[Ka,Jp,Jg,Jb,Jf,Jh],[Ka,Ja,JQ,Jg,Jb,Jf],[Ka,Ja,Jg,Jb,Jq,Jh],[Jp,Kv,Jg,Jb,Jf,Jh],[Jp,Jl,Jg,Jb,JV,Jh],[Jp,Jl,Jg,Jb,Jn,Jh],[Jp,Jl,Jg,Jb,Jo,Jh],[Jp,Jl,Jg,Jb,Jq,Jh],[Jp,KY,Jg,Jb,Jf,Jh],[Jp,KZ,Jg,Jb,Jf,Jh],[Jp,Jc,JK,Jg,Jb,Jf],[Jp,JJ,Jd,Jg,Jb,Jf],[Ke,Jl,Jg,Jb,Jq,Jh],[Ja,Kv,Jg,Jb,Jq,Jh],[Ja,Jl,JN,Jg,Jb,Jf],[Ja,Jl,Jc,Jg,JD,Jh],[Ja,Jl,Jd,Jg,JD,Jh],[Ja,Jl,JQ,Jb,Jq,Jh],[Ja,Jl,Jg,JD,Jq,Jh],[Ja,Jl,Jg,JD,Jh],[Ja,Jl,Jg,Jb,JH,Jh],[Ja,Jl,Jg,Jb,JH,KA],[Ja,KY,Jg,Jb,Jq,Jh],[Ja,KZ,Jg,Jb,Jq,Jh],[Ja,K0,K1,Jg,Jb],[Ja,JN,Jc,Jd,Jb,Jf],[Ja,JN,Jc,Jg,Jb,Jf],[Ja,JN,Jd,Jg,Jb,Jf],[Ja,JN,Jg,Je,Jb,Jf],[Ja,JN,Jg,Jb,Jf],[Ja,JN,Jg,Jb,Jf,Jh],[Ja,QT,Jg,Je,Jb,Jf],[Ja,QT,Jg,Jb,Jf,Jh],[Ja,Jt,JJ,Jd,Jb,Jn],[Ja,Jt,Jd,Jg,JD,Jh],[Ja,Jc,JJ,Jd,Jb,JB],[Ja,Jc,JJ,Jd,Jb,Jq],[Ja,Jc,QX,Jd,Jb,JB],[Ja,Jc,Ju,JK,Jb,Jo],[Ja,Jc,Ju,Jg,JD,Jh],[Ja,Jc,Jd,JK,Jb,JC],[Ja,Jc,Jd,JK,Jb,Jq],[Ja,Jc,Jd,Q2,Jb,JC],[Ja,Jc,Jd,JQ,JD,Jh],[Ja,Jc,Ky,Jg,Jb,Jq],[Ja,Jc,JK,Jg,Jb,Jo],[Ja,Jc,JK,Jg,Jb,Jq],[Ja,Kw,Jd,Jg,Jb,Jq],[Ja,JJ,Jd,Jg,Jb,Jn],[Ja,JJ,Jd,Jg,Jb,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 57) (nx := stop_x_4) (decHints stop_P 240 [0x97f00f13ffdeda2f,0xf13ffded61f4f0df,0x4b1e31f80f30f400,0x6db0f6d90f4043b0,0x10f20f30f90fb0f0,0x0f20f33f2c24f41d,0x02f94f04020f30fd,0xdff1ffcb0f02fb0f,0xa0df66f02c02f6a0,0x18f22f12fdc0df01,0x0f30f94fb0f322f0,0xf20f10f1d10f14f1,0x6d03030fc4f2c3d0,0xdd66fbc0df12f02c,0x13ffded97fdd023f,0xf71f51f71f62f00f,0x1fc0fa6f51f96f71,0xda6fa6f10f10f7d9,0x0f20f20f3d7d81f1,0x8d3de21dfd0fc0fc,0xf92f28f2d391f91f,0x74f61f80f30f8d40,0x0d42fe60dfa0f32f,0x2b0df42f32f82f0d,0x0df74f2b84f0decf,0x0dfa4fecf2b0dfe6,0xc74f4ecfb4fa4fee,0x2f31f52f42c32f42,0xa4f3d7d96f97f2d7,0xc42f780df2c780df,0x72f8d51f2c780df2,0x3b0d5f0dfb0f4b4f,0x0df23f76f418f86f,0x8f1dd0f97f17b107,0x70dfe21df92f81f2,0x80df62f41f5b0df0,0xf97f40f070df97f8,0xf72f97f070df880d,0xc3b24fdd72f14f22,0xbf1f433f6d6d3b3f,0x00000c4f02f02f4b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 246 = stop_d_5.length := rfl
def stop_d_6 : List (List Nat) := [[KB,Jj,Ji,Ja,Jc,Jb,JC],[KB,Jj,Ja,Jc,Jd,Jb,JC],[KB,Ja,Jc,Jd,Jg,Jb,JC],[KC,Jj,Ji,Ja,Jd,Jb,JB],[KC,Ji,Ja,Jc,Jd,Jb,JB],[KC,Ja,Jc,Jd,Jg,Jb,JB],[Jy,Jj,Ji,Ja,Jc,Jb,JC],[Jy,Jj,Ji,Ja,Jd,Jb,JB],[Jy,Jj,Ji,Ja,Jg,Jb,Jf],[Jy,Jj,Jk,Ja,Jd,Jb,Jf],[Jy,Jj,Jp,Jc,Jg,Jb,Jf],[Jy,Jj,Ja,Jc,Jd,Jb,JC],[Jy,Ji,Jk,Ja,Jc,Jb,Jf],[Jy,Ji,Jp,Jd,Jg,Jb,Jf],[Jy,Ji,Ja,Jc,Jd,Jb,JB],[Jy,Jk,Ja,Jl,Jg,Jb,Jf],[Jy,Jk,Ja,Jl,Jb,Jf],[Jy,Jk,Ja,Jc,Jd,Jb,Jf],[Jy,Jk,Ja,Jc,Jg,Jb,Jf],[Jy,Jk,Ja,Jc,Jb,Jf],[Jy,Jk,Ja,Jd,Jg,Jb,Jf],[Jy,Jk,Ja,Jd,Jb,Jf],[Jy,Jk,Ja,Jg,Jb,Jf],[Jy,Jp,Jl,Jc,Jg,Jb,Jf],[Jy,Jp,Jl,Jd,Jg,Jb,Jf],[Jy,Jp,Jl,Jg,Jb,Jf],[Jy,Ja,Jc,Jd,Jg,Jb,JB],[Jy,Ja,Jc,Jd,Jg,Jb,JC],[KD,Jj,Ji,Ja,Jd,Jb,Jf],[KD,Ji,Ja,Jc,Jd,Jb,Jf],[KD,Ja,Jc,Jd,Jg,Jb,Jf],[KE,Jj,Ji,Ja,Jc,Jb,Jf],[KE,Jj,Ja,Jc,Jd,Jb,Jf],[KE,Ja,Jc,Jd,Jg,Jb,Jf],[QB,Ja,Jl,Jg,Je,Jb,Jf],[JI,Jr,Ja,Jc,Jb,Jo,Jh],[JI,Js,Ja,Jd,Jb,Jn,Jh],[JI,Jp,Jc,Jd,Je,Jb,Jf],[JI,Jp,Jc,Jd,Jb,Jf,Jh],[JI,QO,Jc,Jd,Je,Jb,Jf],[JI,QO,Jc,Jd,Jb,Jf,Jh],[JI,Ja,Jl,Jg,Je,Jb,Jf],[JI,Ja,Jl,Jg,Jb,Jf,Jh],[JI,Ja,Jt,Jc,Jd,Jb,Jf],[JI,Ja,Jt,Jd,Jg,Jb,Jf],[JI,Ja,Jc,JJ,Jd,Jb,Jf],[JI,Ja,Jc,Ju,Jd,Jb,Jf],[JI,Ja,Jc,Ju,Jg,Jb,Jf],[JI,Ja,Jc,Jd,JK,Jb,Jf],[JI,Ja,Jc,Jd,JQ,Jb,Jf],[JI,Ja,Jc,Jd,Jb,Jn,Jh],[JI,Ja,Jc,Jd,Jb,Jo,Jh],[JI,Ja,Jc,Jd,Jb,Jq,Jh],[KS,Jr,Ja,Jc,Jb,Jo,Jh],[KS,Ja,Jc,Jd,Jb,Jo,Jh],[Jj,Kj,Ji,Ja,Jd,Jb,Jf],[Jj,Jr,Ja,Jt,Jd,Jb,Jf],[Jj,Jr,Ja,Jc,Jb,Jo,Jh],[Jj,Ji,Kk,Ja,Jc,Jb,Jf],[Jj,Ji,Ja,Jc,JJ,Jb,Jf],[Jj,Ji,Ja,Jc,Jb,Jf,KK],[Jj,Ji,Ja,Jc,Jb,JC,Jh],[Jj,Ji,Ja,Jc,Jb,JC,JY],[Jj,Ji,Ja,Jc,Jb,Jo,Jh],[Jj,Ji,Ja,Jd,JK,Jb,Jf],[Jj,Ji,Ja,Jd,Jb,Jf,KL],[Jj,Ji,Ja,Jd,Jb,JB,Jh],[Jj,Ji,Ja,Jd,Jb,JB,JX],[Jj,Ji,Ja,Jd,Jb,Jn,Jh],[Jj,Ji,Ja,Jg,Jb,Jf,Jh],[Jj,Kk,Ja,Jc,Jd,Jb,Jf],[Jj,JA,Ja,Jc,Jd,Jb,Jh],[Jj,JA,Ja,Jd,Kz,Jb,Jf],[Jj,JA,Ja,Jd,Je,Jb,JB],[Jj,JA,Ja,Jd,Je,Jb,Jh],[Jj,JA,Ja,Jd,J4,Jb,Jf],[Jj,JA,Ja,Jd,Jb,Jh],[Jj,JA,Ja,Jg,Je,Jb,Jf],[Jj,Js,Ja,Ju,Jd,Jb,Jf],[Jj,Js,Ja,Jd,Jb,Jo,Jh],[Jj,Jk,Ja,Jd,Jb,Jf,Jh],[Jj,JM,Ja,Jd,Je,Jb,Jf],[Jj,Jp,Jc,Jg,Jb,Jf,Jh],[Jj,Ja,Jt,Jd,Jb,Jo,Jh],[Jj,Ja,Jc,JJ,Jd,Jb,Jf],[Jj,Ja,Jc,Ju,Jb,Jo,Jh],[Jj,Ja,Jc,Jd,JK,Jb,Jo],[Jj,Ja,Jc,Jd,Je,JD,JB],[Jj,Ja,Jc,Jd,Jb,JC,Jh],[Jj,Ja,Jc,Jd,Jb,JC,JY],[Jj,Ja,Jc,Jd,Jb,Jo,KL],[Jj,Ja,Jc,Jd,Jb,Jo,JX],[Jj,Ja,Jc,Jd,Jb,Jq,Jh],[Jj,Ja,Jc,Jd,Jb,Jq,JX],[Jj,Ja,Jc,Jg,Je,JD,Jf],[Jj,Ja,Jc,Jg,Jb,Jo,Jh],[Jj,Ja,Jc,Jg,Jb,Jq,Jh],[Jj,Ja,JJ,Jd,Jb,Jf],[J6,Jr,Ja,Jc,Jd,Jb,Jf],[J6,Js,Ja,Ju,Jd,Jb,Jf],[J6,Ja,Jc,Ju,Jb,Jo,Jh],[J6,Ja,Jc,Jd,Jb,Kt,Jh],[J6,Ja,Jc,Jd,Jb,Jo,Jh],[Kj,Ji,Ja,Jc,Jd,Jb,Jf],[Kj,Ja,Jc,Jd,Jg,Jb,Jf],[Kj,Ja,Jc,Jd,Jb,JB],[KT,Jp,Jc,Jg,Je,Jb,Jf],[Jz,Jr,Ja,Jc,Jd,Jb,Jh],[Jz,0x0f0f0f0ffcfcfcfc,Ja,Jc,Jd,Je,Jb],[Jz,Ji,Ja,Jc,Kx,Jb,Jf],[Jz,Ji,Ja,Jc,Jd,Jb,Jh],[Jz,Ji,Ja,Jc,Je,Jb,JC],[Jz,Ji,Ja,Jc,Je,Jb,Jh],[Jz,Ji,Ja,Jc,J5,Jb,Jf],[Jz,Ji,Ja,Jc,Jb,Jh],[Jz,Ji,Ja,Jg,Je,Jb,Jf],[Jz,JA,Ja,Jg,Je,Jb,Jf],[Jz,Js,Ja,Jc,Jd,Jb,Jh],[Jz,Js,Ja,Jd,Jb,Jh],[Jz,Jp,Jc,Jg,Je,Jb,Jf],[Jz,Ke,Jc,Jg,Je,Jb,Jf],[Jz,Ja,Jt,Jd,Jb,Jh],[Jz,Ja,Jc,Qk,Je,Jb],[Jz,Ja,Jc,Ju,Jd,Jb,Jh],[Jz,Ja,Jc,Jd,Ky,Je,Jb],[Jz,Ja,Jc,Jd,Ky,Jb],[Jz,Ja,Jc,Jd,Ky,Jb,Jh],[Jz,Ja,Jc,Jd,Jg,Jb,Jh],[Jz,Ja,Jc,Jd,Jb,KL],[Jz,Ja,Jc,Jd,Jb,JX],[Jz,Ja,Jc,Jg,Je,JD,Jf],[Jz,Ja,Jc,Jg,Je,Jb,Jh],[Jz,Ja,Jc,Jg,Jb,Jq,Jh],[Jz,Ja,Jc,Jg,Jb,Jh],[KU,Ja,Jc,Ju,Jd,Jb,Jh],[KU,Ja,Jc,Jd,Je,Jb],[KU,Ja,Jc,Jd,Jb,Jh],[Jr,Ji,Ja,Jt,Jc,Jb,Jf],[Jr,Ji,Ja,Jc,Jb,Jn,Jh],[Jr,J8,Ja,Jt,Jc,Jb,Jf],[Jr,JA,Ja,Jc,Jd,Jb,Jh],[Jr,JA,Ja,Jc,Jb,Jh],[Jr,Jp,Jc,Jg,Je,Jb,Jf],[Jr,Jp,Jc,Jg,Jb,Jf,Jh],[Jr,Ja,Jt,Jc,Jd,Jb,Ks],[Jr,Ja,Jt,Jc,Jd,Jb,Jn],[Jr,Ja,Jt,Jc,Jd,Jb,Jo],[Jr,Ja,Jt,Jc,J3,Jb,Jf],[Jr,Ja,Jt,Jc,Jg,Jb,Jf],[Jr,Ja,Jt,Jc,Jb,Jo],[Jr,Ja,Jt,Jd,Jg,Jb,Jf],[Jr,Ja,Jt,Jd,Jb,Jn],[Jr,Ja,Jt,Jg,Jb,Jf],[Jr,Ja,Jc,Ju,Jd,Jb,Jn],[Jr,Ja,Jc,Ju,Jg,Jb,Jf],[Jr,Ja,Jc,Ju,Jb,Jo],[Jr,Ja,Jc,Jd,JK,Jb,Jf],[Jr,Ja,Jc,Jd,JQ,Jb,Jf],[Jr,Ja,Jc,JQ,Jg,Jb,Jf],[Jr,Ja,Jc,Jg,Jb,Jn,Jh],[Jr,Ja,Jc,Jg,Jb,Jo,Jh],[Jr,Ja,Jc,Jg,Jb,Jq,Jh],[KV,Js,Ja,Jd,Jb,Jn,Jh],[KV,Ja,Jc,Jd,Jb,Jn,Jh],[Ji,Js,Ja,Jc,Ju,Jb,Jf],[Ji,Js,Ja,Jd,Jb,Jn,Jh],[Ji,Jk,Ja,Jc,Jb,Jf,Jh],[Ji,JM,Ja,Jc,Je,Jb,Jf],[Ji,Jp,Jd,Jg,Jb,Jf,Jh],[Ji,Ja,Jt,Jd,Jb,Jn,Jh],[Ji,Ja,Jc,JJ,Jd,Jb,Jn],[Ji,Ja,Jc,Ju,Jb,Jn,Jh],[Ji,Ja,Jc,Jd,JK,Jb,Jf],[Ji,Ja,Jc,Jd,Je,JD,JC],[Ji,Ja,Jc,Jd,Jb,JB,Jh],[Ji,Ja,Jc,Jd,Jb,JB,JX],[Ji,Ja,Jc,Jd,Jb,Jn,KK],[Ji,Ja,Jc,Jd,Jb,Jn,JY],[Ji,Ja,Jc,Jd,Jb,Jq,Jh],[Ji,Ja,Jc,Jd,Jb,Jq,JY],[Ji,Ja,Jc,JK,Jb,Jf],[Ji,Ja,Jd,Jg,Je,JD,Jf],[Ji,Ja,Jd,Jg,Jb,Jn,Jh],[Ji,Ja,Jd,Jg,Jb,Jq,Jh],[J8,Js,Ja,Jc,Jd,Jb,Jf],[J8,Ja,Jt,Jd,Jb,Jn,Jh],[J8,Ja,Jc,Jd,Jb,Ks,Jh],[J8,Ja,Jc,Jd,Jb,Jn,Jh],[Kk,Ja,Jc,Jd,Jg,Jb,Jf],[Kk,Ja,Jc,Jd,Jb,JC],[KW,Jp,Jd,Jg,Je,Jb,Jf],[JA,Js,Ja,Jc,Jd,Jb,Jh],[JA,0x33333333fcfcfcfc,Ja,Jc,Jd,Je,Jb],[JA,Jp,Jd,Jg,Je,Jb,Jf],[JA,Ke,Jd,Jg,Je,Jb,Jf],[JA,Ja,Qd,Jd,Je,Jb],[JA,Ja,Jt,Jc,Jd,Jb,Jh],[JA,Ja,Jc,Kw,Jd,Je,Jb],[JA,Ja,Jc,Kw,Jd,Jb],[JA,Ja,Jc,Kw,Jd,Jb,Jh],[JA,Ja,Jc,Ju,Jb,Jh],[JA,Ja,Jc,Jd,Jg,Jb,Jh],[JA,Ja,Jc,Jd,Jb,KK],[JA,Ja,Jc,Jd,Jb,JY],[JA,Ja,Jd,Jg,Je,JD,Jf],[JA,Ja,Jd,Jg,Je,Jb,Jh],[JA,Ja,Jd,Jg,Jb,Jq,Jh],[JA,Ja,Jd,Jg,Jb,Jh],[KX,Ja,Jt,Jc,Jd,Jb,Jh],[KX,Ja,Jc,Jd,Je,Jb],[KX,Ja,Jc,Jd,Jb,Jh],[Js,Jp,Jd,Jg,Je,Jb,Jf],[Js,Jp,Jd,Jg,Jb,Jf,Jh],[Js,Ja,Jt,Jc,Jd,Jb,Jo],[Js,Ja,Jt,Jd,Jg,Jb,Jf],[Js,Ja,Jt,Jd,Jb,Jn],[Js,Ja,Jc,JJ,Jd,Jb,Jf],[Js,Ja,Jc,Ju,Jd,Jb,Jn],[Js,Ja,Jc,Ju,Jd,Jb,Kt],[Js,Ja,Jc,Ju,Jd,Jb,Jo],[Js,Ja,Jc,Ju,Jg,Jb,Jf],[Js,Ja,Jc,Ju,Jb,Jo],[Js,Ja,Jc,Jd,JQ,Jb,Jf],[Js,Ja,Ju,Jd,J2,Jb,Jf],[Js,Ja,Ju,Jd,Jg,Jb,Jf],[Js,Ja,Ju,Jd,Jb,Jn],[Js,Ja,Ju,Jg,Jb,Jf],[Js,Ja,Jd,JQ,Jg,Jb,Jf],[Js,Ja,Jd,Jg,Jb,Jn,Jh],[Js,Ja,Jd,Jg,Jb,Jo,Jh],[Js,Ja,Jd,Jg,Jb,Jq,Jh],[Jk,Jp,Jl,Je,Jb,Jf],[Jk,Jp,Jc,Je,Jb,Jf],[Jk,Jp,Jd,Je,Jb,Jf],[Jk,Jp,Jg,Je,Jb,Jf],[Jk,Ja,Jl,K0,Jb,Jf],[Jk,Ja,Jl,K1,Je,Jb],[Jk,Ja,Jl,Jg,Jb,Jf,Jh],[Jk,Ja,Jl,Je,Jb,Jf,JH],[Jk,Ja,Jl,Je,Jb,Jf,Jq],[Jk,Ja,Jl,Je,Jb,JH],[Jk,Ja,Jl,KJ,Jb,Jf],[Jk,Ja,Jl,Jb,Jf,Jh],[Jk,Ja,K0,Jc,Jb,Jf],[Jk,Ja,K0,Jd,Jb,Jf],[Jk,Ja,K0,Jg,Jb,Jf],[Jk,Ja,K1,Jc,Je,Jb],[Jk,Ja,K1,Jd,Je,Jb],[Jk,Ja,K1,Jg,Je,Jb],[Jk,Ja,Jc,Kx,Jb,Jf],[Jk,Ja,Jc,K2,Je,Jb],[Jk,Ja,Jc,Jd,Jb,Jf,Jh],[Jk,Ja,Jc,Jg,Jb,Jf,Jh],[Jk,Ja,Jc,Je,Jb,Jf,JC],[Jk,Ja,Jc,Je,Jb,Jf,JH],[Jk,Ja,Jc,Je,Jb,Jf,Jo],[Jk,Ja,Jc,Je,Jb,Jf,Jq],[Jk,Ja,Jc,Je,Jb,JC],[Jk,Ja,Jc,Je,Jb,JH],[Jk,Ja,Jc,J5,Jb,Jf],[Jk,Ja,Jc,KJ,Jb,Jf],[Jk,Ja,Jc,Jb,Jf,Jh],[Jk,Ja,Jd,Kz,Jb,Jf],[Jk,Ja,Jd,K4,Je,Jb],[Jk,Ja,Jd,Jg,Jb,Jf,Jh],[Jk,Ja,Jd,Je,Jb,Jf,JB],[Jk,Ja,Jd,Je,Jb,Jf,JH],[Jk,Ja,Jd,Je,Jb,Jf,Jn],[Jk,Ja,Jd,Je,Jb,Jf,Jq],[Jk,Ja,Jd,Je,Jb,JB],[Jk,Ja,Jd,Je,Jb,JH],[Jk,Ja,Jd,J4,Jb,Jf],[Jk,Ja,Jd,KJ,Jb,Jf],[Jk,Ja,Jd,Jb,Jf,Jh],[Jk,Ja,Jg,Je,KJ,Jb,Jf],[Jk,Ja,Jg,Je,Qn,Jb,Jf],[Jk,Ja,Jg,Je,Km,Jb,Jf],[Jk,Ja,Jg,Je,Jm,Jb,Jf],[Jk,Ja,Jg,Je,Kn,Jb,Jf],[Jk,Ja,Jg,Je,Jb,Jf],[Jk,Ja,Jg,Je,Jb,Jf,JH],[Jk,Ja,Jg,Je,Jb,Jf,JV],[Jk,Ja,Jg,Je,Jb,Jf,Jn],[Jk,Ja,Jg,Je,Jb,Jf,Jo],[Jk,Ja,Jg,Je,Jb,Jf,Jq],[Jk,Ja,Jg,Je,Jb,Jf,Jh],[Jk,Ja,Jg,Je,Jb,JH],[Jk,Ja,Jg,KJ,Jb,Jf],[Jk,Ja,Jg,Jb,Jf,Jh],[QK,Ja,Jg,Je,Jb,Jf],[JM,Ja,Jl,Jg,Je,Jb,Jf],[JM,Ja,Jc,Jd,Je,Jb,Jf],[JM,Ja,Jc,Jg,Je,Jb,Jf],[JM,Ja,Jd,Jg,Je,Jb,Jf],[JM,Ja,Jg,Je,Jb,Jf],[JM,Ja,Jg,Je,Jb,Jf,Jq],[Ka,Ja,Jg,Je,Jb,Jf],[Ka,Ja,Jg,Jb,Jf,Jh],[Jp,Jl,Jc,Jg,Jb,Jf,Jh],[Jp,Jl,Jd,Jg,Jb,Jf,Jh],[Jp,Jl,Jg,Je,Qn,Jb,Jf],[Jp,Jl,Jg,Je,Km,Jb,Jf],[Jp,Jl,Jg,Je,Jm,Jb,Jf],[Jp,Jl,Jg,Je,Kn,Jb,Jf],[Jp,Jl,Jg,Je,Jb,Jf,JV],[Jp,Jl,Jg,Je,Jb,Jf,Jn],[Jp,Jl,Jg,Je,Jb,Jf,Jo],[Jp,Jl,Jg,Je,Jb,Jf,Jq],[Jp,Jl,Jg,Je,Jb,Jf,Jh],[Jp,Jl,Jg,Jb,Jf,Jh],[Jp,Jt,Jd,Jg,Jb,Jf,Jh],[Jp,Jc,Ju,Jg,Jb,Jf,Jh],[Jp,Jc,Jd,JQ,Jb,Jf,Jh],[Jp,Jc,Jd,Jg,Jb,Jn,Jh],[Jp,Jc,Jd,Jg,Jb,Jo,Jh],[Jp,Jc,Jd,Jg,Jb,Jq,Jh],[Ke,Jl,Jg,Je,Jb,Jf,Jq],[Ke,Jc,Jd,Jg,Jb,Jq,Jh],[Ja,Kv,Jg,Jb,Jf,Jh],[Ja,Jl,Jc,Jd,Jb,Jq,Jh],[Ja,Jl,Jc,Jg,Je,JD,Jf],[Ja,Jl,Jc,Jg,Jb,Jo,Jh],[Ja,Jl,Jc,Jg,Jb,Jq,Jh],[Ja,Jl,Jd,Jg,Je,JD,Jf],[Ja,Jl,Jd,Jg,Jb,Jn,Jh],[Ja,Jl,Jd,Jg,Jb,Jq,Jh],[Ja,Jl,JQ,Jg,Jb,Jf,Jh],[Ja,Jl,Jg,Je,JD,Jf],[Ja,Jl,Jg,Je,JD,Jf,Jq],[Ja,Jl,Jg,Je,Jb,Jf,Q6],[Ja,Jl,Jg,Je,Jb,Jf,JH],[Ja,Jl,Jg,Je,Jb,JH],[Ja,Jl,Jg,Je,Jb,Jq,Jh],[Ja,Jl,Jg,KJ,Jb,Jf],[Ja,Jl,Jg,Jb,JV,Jh],[Ja,Jl,Jg,Jb,Jn,Jh],[Ja,Jl,Jg,Jb,Jo,Jh],[Ja,Jl,Jg,Jb,Jq,Jh],[Ja,KY,Jg,Jb,Jf,Jh],[Ja,KZ,Jg,Jb,Jf,Jh],[Ja,Jt,Jc,JJ,Jd,Jb,Jf],[Ja,Jt,Jc,Qh,Jd,Jb,Jf],[Ja,Jt,Jd,J3,Jb,Jn,Jh],[Ja,Jt,Jd,Jg,Jb,Ks,Jh],[Ja,Jt,Jd,Jg,Jb,Jn,Jh],[Ja,Jt,Jd,Jg,Jb,Jo,Jh],[Ja,Jt,Jd,Jg,Jb,Jq,Jh],[Ja,Jc,Kw,Jd,Jb,Jo],[Ja,Jc,JJ,Jd,Jg,Jb,Jf],[Ja,Jc,JJ,Jd,Je,Jb,Jn],[Ja,Jc,JJ,Jd,Jb,JC],[Ja,Jc,JJ,Jd,Jb,Jn],[Ja,Jc,JJ,Jd,Jb,Jn,Jh],[Ja,Jc,JJ,Jd,Jb,Jo],[Ja,Jc,Qh,Jd,Jb,Jn,Jh],[Ja,Jc,Ju,Jd,JK,Jb,Jf],[Ja,Jc,Ju,Jd,Qm,Jb,Jf],[Ja,Jc,Ju,J2,Jb,Jo,Jh],[Ja,Jc,Ju,Jg,Jb,Jn,Jh],[Ja,Jc,Ju,Jg,Jb,Kt,Jh],[Ja,Jc,Ju,Jg,Jb,Jo,Jh],[Ja,Jc,Ju,Jg,Jb,Jq,Jh],[Ja,Jc,Jd,Ky,Jb,Jn],[Ja,Jc,Jd,JK,Jg,Jb,Jf],[Ja,Jc,Jd,JK,Je,Jb,Jo],[Ja,Jc,Jd,JK,Jb,JB],[Ja,Jc,Jd,JK,Jb,Jn],[Ja,Jc,Jd,JK,Jb,Jo],[Ja,Jc,Jd,JK,Jb,Jo,Jh],[Ja,Jc,Jd,Qm,Jb,Jo,Jh],[Ja,Jc,Jd,JQ,Jb,Jn,Jh],[Ja,Jc,Jd,JQ,Jb,Jo,Jh],[Ja,Jc,Jd,JQ,Jb,0xfffffffffc00fc00,Jh],[Ja,Jc,Jd,JQ,Jb,Jq,Jh],[Ja,Jc,Jd,J2,Jb,Jn,Jh],[Ja,Jc,Jd,J2,Jb,Kt,Jh],[Ja,Jc,Jd,J2,Jb,Jo,Jh],[Ja,Jc,Jd,J2,Jb,0xfffffffffcccfccc,Jh],[Ja,Jc,Jd,J3,Jb,Ks,Jh],[Ja,Jc,Jd,J3,Jb,Jn,Jh],[Ja,Jc,Jd,J3,Jb,Jo,Jh],[Ja,Jc,Jd,J3,Jb,0xfffffffffcf0fcf0,Jh],[Ja,Jc,Jd,Jg,JD,Jq,Jh],[Ja,Jc,Jd,Jg,JD,Jh],[Ja,Jc,Jd,Jg,Jb,JB,Jh],[Ja,Jc,Jd,Jg,Jb,JB,JX],[Ja,Jc,Jd,Jg,Jb,JC,Jh],[Ja,Jc,Jd,Jg,Jb,JC,JY],[Ja,Jc,Jd,Jg,Jb,JV,Jh],[Ja,Jc,JK,Jg,Jb,Jf],[Ja,JJ,Jd,Jg,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 246) (nx := stop_x_5) (decHints stop_P 1552 [0x40c4f12f71f4f1df,0x3b0300bf22fa2f40,0xd38fdc8da2f7d71f,0x7ddc1bf4048f2c48,0xf2b1b1df30d8f2c3,0x1fed32b4bf41f413,0x2b281dffced3b065,0xdbb9b49f46d3ded3,0xfddfd0cdc5bf61fe,0xf2c6dfc6f0df4b0d,0xf403b0dd41f2c434,0x4040676f3b030600,0xf539f060d215f062,0xb108b40108b606a0,0x3bcfd40df41e1df7,0x52a0fcc242f90f2b,0x2f9b4514f4b0f90f,0xf52f90f3b20dcc36,0xcc04bccb4f2b3224,0xfcc016f0dcc04a0f,0xb8f60a4f52fb0f42,0xf72f20aa2f38ffb0,0x1f1bf72fb8f0860d,0xfbbf81f2d63f9bf7,0xf81f161dfcbf061d,0xaf4c5f81f361dfa5,0xd73fe1fc91df20ff,0xf73f79fe21dfdbf1,0x5f99f28f73febf30,0x62de1f8a1df91f34,0x82ff8f7d9f4d8f9b,0x4a6f23f023f7018f,0x1dfbb2b96f23f82f,0x010fa50df0a82fbb,0xdf279f0c10fa50df,0x1df34fa6f0c1dc91,0x5e1df77f272f40cc,0x87f07af20f91f2d4,0x7096ffb04fccf10f,0x404ae1df040c0f4b,0x18ffb0fb04ce1df0,0xa0df404f023ffb60,0xd0f2cc0f23f04f6d,0xf1dfcb82f3bccfcb,0x0f2d1d2d0f82f3b0,0xf640f33f0a92f243,0x70f0f7f92f40f487,0xf2b692f4fb4033f4,0x1a2f363b3d0df348,0x8fd9f58f70b6f9b0,0x0f3b2f0b2f70a1f7,0x0dfc6fb2f3a1f9bf,0x3f390df6c2fa1ff6,0x50f7be0f03caf034,0xf013b6f73d7f368f,0xb08bcaf03030fbe0,0xc03030603fb0a1f3,0xf3b0ee1dfcb188f2,0x0fec0df388fc2f68,0x4fd2f043fa1f33b5,0x0ad4f039b38b317d,0x50dfe4f0e4f950df,0xff80df6b1fd6f0a9,0xf06cf1c1f98f04e6,0x0f6fd6fd1fccbdf4,0x8f40e4f05f6a0f4c,0x1f20eafad1f072fa,0xf60f020450df05f1,0xfe3f0450dfa8f2c1,0xdf2b6f06b1feafa0,0x2c0dff4f1a0df450,0x7f450dff6f2180df,0xd4f0180df450df00,0xb324092f0d2011f2,0x325f11fa15f0b8f2,0xa8fe6f60211f005f,0xf0308d1df11f15f0,0x8f025f07fe6f8c0d,0x0fcf4c0e2f6011fc,0x53fe2f0960df53f5,0x0f0c63f9bf5cbf0c,0x4fe3f0d7f67f34ff,0xf0c6f4cf3f2f1dfe,0xe1f3ae1df77f5353,0x03035f4b70faf45f,0x037e1df03035e1df,0x0b2f4c6058f4c04c,0xb2ff3f6ba0df3f3f,0xb161df63f5e1f35f,0xf42f1dfcb55f2c53,0x55fa1f43f1dfcba1,0xb1f365fe3f6065f5,0x5f4c30d6f3bd0e7f,0x0171fbb640d0df36,0x017f75f7b70e8f2b,0xbb98f040bbc1f017,0xbb082f408b04e8f0,0xcb109f2c040bb040,0x09fc2f17f401f1df,0x82fbb475f6c0dfbb,0x0bb01760f01f0e6f,0xf19f0e5f10401f04,0x3065fa0f5021f501,0xf053f27f3e2f9b45,0x029f33fc71dfcc70,0x27f36010f95f0dfb,0xf40f85f0d87f0fcf,0x85fac71df039f6e8,0x2f050fcf95f21f50,0x19f6a0dffcf5e0fd,0xcf29f5080df1c0df,0x21f080dffcf037ff,0xf027f43f605b71df,0x9cf21f095f421f39,0xdf37f43fac0df040,0x270df121f2bf0b71,0xdf270df141f581df,0x6d6bf270df1fc681,0xb12dcdd59f270df1,0xaf37b312bb81df17,0xc9f4581df0d1df21,0xb32b251f83f7bf0c,0xb0df13a81df7bf17,0x21280fd81df17b36,0xb15369f283f0c86f,0x91df17b122babf17,0x7b12af97f1dc19be,0xb4137b31dc7a1df1,0x12af070df10c1bb7,0x0312bbbf17b0c17b,0xd1dfc5f99f0c77f6,0xa3f0c0cf3b681dfc,0xc53db5f32b57dcbf,0x3391dfa3f1c5f7bd,0x93f17b312fa5f17b,0x0c74f515176f531f,0xbf17b2bf81df5b5f,0xcf6bfdd1df47b9bd,0x9b28d79f5a1df0c1,0x199f7bdc261f89f4,0xbf17b2d91df5a1df,0xf1f3a1df17b422fe,0x89f0c32f212100f2,0xdb9f0ccd7bdc8bf2,0xcf0cfc9f0cdcfbff,0xacf18ca9f47f17b1,0x02fba1df17b0c1dc,0xb9f0c84ffbf17bdc,0x0e1df191dffbf3bf,0x0df7f0df59ffd1df,0xf2dc980df0c47f98,0x2dc2dc22f0df2b1d,0xb1df706b1df1412b,0xdf148b1df13bd9fb,0xcb1df2cfeb1df9b1,0x13b0dff60df3b1df,0x60df0c1df0cdb1df,0xb0dfab1df3cf57ff,0xcf21b0df1c1df213,0xdf2c1df23bfecf2e,0xdfae0df4c1df21b0,0xfd5f681dfecf23c1,0xfaf0df8c1df6bf34,0x48c1dfd5f5cf2b1d,0xdf103f2cc3f3b1df,0xd40df9f0df42c1c1,0xcf34f5cf59f581df,0x4f4cf2cc3f2c1df4,0xfd5f4b8b19f4cf0f,0xf8b75f8c1df48b50,0x50f75fc3fbf0df16,0x1f0df2c7cf57f48b,0xf48b68f17f7cf16f,0x2b90f23e9fb3f24c,0xf391df7e0dfcbd9f,0xdfa3f3b4cbc5f4f9,0xf0afd91dff9f48b1,0x9b1df5a1df43cb99,0xf39c3c1df3bf0af3,0xa81df2c680df2cf5,0x680df06fde0dfa9f,0x2d3fab1df680df2c,0x0df12b213f1af0c4,0xdfcb1df0c6b0df8f,0x170df66f8cf316b0,0xf94f217b2c1db1df,0x3bd5f2cb2c9f345c,0xbb48c1df5cb50cf3,0xf170dfc3f2cb21cf,0xf7bf170df7cf160d,0xf0c1df3cf6b1df47,0xf5f3160df4c1dfe9,0x9c06fd3f160df42f,0x8d1df081df23b6cf,0xb9cff71df24e5f23,0xf3850dfae3f4bd2b,0x0f6f321f3a0f60ea,0xdf0a8f4a0f005f3b,0xf07f3271dfe9fcc0,0x4fbb040bb4e1dfb0,0xb9b0f3f2f1df2d41,0x690df4bb2f3f81fb,0xd491f2f1df62fe3f,0x2fe3f014f78ff3fb,0x4fbb2f3f20fbbbde,0xa87f370f850df4c6,0x7f30d6085f4750df,0xd095f4011f29f402,0xdaf37f4e9f9c0df0,0x24f303039e1df52f,0xf52b004fccfe1f3b,0x4ffb45f52b304f73,0xffafccf890df3b50,0xf70f3b4f87ff8f04,0xb64f70fb8f87f024,0x415f0339f0750dff,0xf625fb71df0f5fcc,0xc0f7fc71df40de1d,0x03cc0e7fd1f3404c,0x480df8b480df0303,0x480df8b88f09fd3f,0x5fd0f06f0aff9f8b,0xbf4e1df55fba0df5,0x8f9e1dfd0fda0df2,0x8b3ba4f0de1df8bc,0x04040408b40303b0,0x0f1dfe1f5cc1df3b,0x0bb3f1df2d2467f3]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 391 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[Kh,Jz,Ja,Jc,Jd,Je,Jb],[Kh,JA,Ja,Jc,Jd,Je,Jb],[KB,Ji,Ja,Jc,Jd,Jb,JC],[KB,Ja,Jc,Jd,Jb,JC],[Ki,Jz,Ja,Jc,Jd,Je,Jb],[Ki,JA,Ja,Jc,Jd,Je,Jb],[KC,Jj,Ja,Jc,Jd,Jb,JB],[KC,Ja,Jc,Jd,Jb,JB],[Qo,Ja,Jl,Jg,Je,Jb,Jf],[Jy,Jj,Ji,Ja,Jc,Jd,Jb,Jf],[Jy,Jj,Ji,Ja,Jc,Jb,Jf],[Jy,Jj,Ji,Ja,Jd,Jb,Jf],[Jy,Jj,Ja,Jl,Jd,Jb,Jf],[Jy,Jj,Ja,Jc,Jd,Jg,Jb,Jf],[Jy,Jj,Ja,Jc,Jd,Jb,JB],[Jy,Jj,Ja,Jc,Jg,Jb,Jf],[Jy,Ji,Ja,Jl,Jc,Jb,Jf],[Jy,Ji,Ja,Jc,Jd,Jg,Jb,Jf],[Jy,Ji,Ja,Jc,Jd,Jb,JC],[Jy,Ji,Ja,Jd,Jg,Jb,Jf],[Jy,Jp,Jc,Jd,Jg,Jb,Jf],[Jy,Ja,Jl,Jc,Jd,Jg,Jb,Jf],[Jy,Ja,Jl,Jc,Jg,Jb,Jf],[Jy,Ja,Jl,Jd,Jg,Jb,Jf],[Jy,Ja,Jl,Jg,Jb,Jf],[Jy,Ja,Jc,Jd,Jb,JB],[Jy,Ja,Jc,Jd,Jb,JC],[KD,Jj,Ja,Jc,Jd,Jb,Jf],[KD,Ja,Jc,Jd,Jb,Jf],[KE,Ji,Ja,Jc,Jd,Jb,Jf],[KE,Ja,Jc,Jd,Jb,Jf],[Qp,Ji,Ja,Jc,Jd,Je,Jb,Jf],[Qp,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Qq,Jj,Ja,Jc,Jd,Je,Jb,Jf],[Qq,Ja,Jc,Jd,Jg,Je,Jb,Jf],[QB,Ja,Jc,Jd,Jg,Je,Jb,Jf],[JZ,Ja,Jl,Jg,Je,Jb,Jf],[JI,Jr,Ja,Jc,Jd,Je,Jb,Jf],[JI,Jr,Ja,Jc,Jd,Jb,Jf,Jh],[JI,Js,Ja,Jc,Jd,Je,Jb,Jf],[JI,Js,Ja,Jc,Jd,Jb,Jf,Jh],[JI,Ja,Jc,Jd,Jg,Je,Jb,Jf],[JI,Ja,Jc,Jd,Jg,Jb,Jf,Jh],[JI,Ja,Jc,Jd,Je,Jb,Jf],[JI,Ja,Jc,Jd,Jb,Jf,Jh],[KS,Jr,Ja,Jc,Jd,Je,Jb,Jf],[KS,Jr,Ja,Jc,Jd,Jb,Jf,Jh],[KS,Ja,Jc,Jd,Jb,Jf,Jh],[Jj,Kj,Ja,Jc,Jd,Jb,Jf],[Jj,Jr,Ja,Jc,Jd,Je,Jb,Jf],[Jj,Jr,Ja,Jc,Jd,Jb,Jf,Jh],[Jj,Ji,Ja,Jc,Kx,Jb,Jf],[Jj,Ji,Ja,Jc,K2,Je,Jb],[Jj,Ji,Ja,Jc,Jd,Jb,Jf,Jh],[Jj,Ji,Ja,Jc,Je,Jb,Jf,JC],[Jj,Ji,Ja,Jc,Je,Jb,Jf,Jo],[Jj,Ji,Ja,Jc,Je,Jb,JC],[Jj,Ji,Ja,Jc,J5,Jb,Jf],[Jj,Ji,Ja,Jc,Jb,Jf,Jh],[Jj,Ji,Ja,Jd,Kz,Jb,Jf],[Jj,Ji,Ja,Jd,K4,Je,Jb],[Jj,Ji,Ja,Jd,Je,Jb,Jf,JB],[Jj,Ji,Ja,Jd,Je,Jb,Jf,Jn],[Jj,Ji,Ja,Jd,Je,Jb,JB],[Jj,Ji,Ja,Jd,J4,Jb,Jf],[Jj,Ji,Ja,Jd,Jb,Jf,Jh],[Jj,Ji,Ja,Jg,Je,Jb,Jf],[Jj,KW,Ja,Jd,Je,Jb,Jf],[Jj,JA,Ja,Jc,Jd,Je,Jb,Jf],[Jj,JA,Ja,Jd,Je,Jb,Jf],[Jj,Js,Ja,Jd,Je,Jb,Jf],[Jj,Js,Ja,Jd,Jb,Jf,Jh],[Jj,Jk,Ja,Jd,Je,Jb,Jf],[Jj,Jp,Jc,Jg,Je,Jb,Jf],[Jj,Ja,Jl,Jd,Jb,Jf,Jh],[Jj,Ja,Jt,Jd,Jb,Jf,Jh],[Jj,Ja,Jc,Ju,Jd,Jb,Jf,Jh],[Jj,Ja,Jc,Jd,Kz,Jb,Jf,Jo],[Jj,Ja,Jc,Jd,JK,Jb,Jf],[Jj,Ja,Jc,Jd,Jg,Jb,Jf,Jh],[Jj,Ja,Jc,Jd,Je,Jb,Jf,QA],[Jj,Ja,Jc,Jd,Je,Jb,Jf,JC],[Jj,Ja,Jc,Jd,Je,Jb,Jf,Jq],[Jj,Ja,Jc,Jd,Je,Jb,JB,Jo],[Jj,Ja,Jc,Jd,Je,Jb,JB,Jq],[Jj,Ja,Jc,Jd,Je,Jb,JC],[Jj,Ja,Jc,Jd,Je,Jb,Jo,Jh],[Jj,Ja,Jc,Jd,J4,Jb,Jf,Jo],[Jj,Ja,Jc,Jd,J5,Jb,Jf],[Jj,Ja,Jc,Jd,Jb,Jf,KL],[Jj,Ja,Jc,Jd,Jb,Jf,JX],[Jj,Ja,Jc,Jd,Jb,JB,Jh],[Jj,Ja,Jc,Jd,Jb,JB,JX],[Jj,Ja,Jc,Jd,Jb,Jn,Jh],[Jj,Ja,Jc,Jd,Jb,Jo,Jh],[Jj,Ja,Jc,Jg,Je,Jb,Jf,Jo],[Jj,Ja,Jc,Jg,Je,Jb,Jf,Jq],[Jj,Ja,Jc,Jg,Jb,Jf,Jh],[J6,Ja,Jc,Ju,Jd,Jb,Jf,Jh],[J6,Ja,Jc,Jd,Jb,Jf,Jh],[Kj,Ja,Jc,Jd,Jb,Jf],[KT,Ji,Ja,Jc,Je,Jb,Jf],[KT,Ja,Jc,Jd,Jg,Je,Jb,Jf],[KT,Ja,Jc,Jg,Je,Jb,Jf],[Jz,Ji,Ja,Jc,Jd,Je,Jb,Jf],[Jz,Ji,Ja,Jc,Je,Jb,Jf],[Jz,Ja,Jc,0xf000f000f300f300,Jd,Jb,Jf],[Jz,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Jz,Ja,Jc,Jd,Je,Jb,JB],[Jz,Ja,Jc,Jd,Je,Jb,Jh],[Jz,Ja,Jc,Jd,0xff0fff0fff0cff0c,Jb,Jf],[Jz,Ja,Jc,Jd,Jb,Jn,Jh],[Jz,Ja,Jc,Jd,Jb,Jh],[Jz,Ja,Jc,Jg,Je,Jb,Jf],[Jz,Ja,Jc,Jg,Je,Jb,Jf,Jq],[Jr,Ji,Ja,Jc,Je,Jb,Jf],[Jr,Ji,Ja,Jc,Jb,Jf,Jh],[Jr,Ja,Jt,Jc,Jd,Jb,Jf],[Jr,Ja,Jc,Ju,Jd,Jb,Jf],[Jr,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Jr,Ja,Jc,Jd,Jg,Jb,Jf,Jh],[Jr,Ja,Jc,Jd,Jb,Jn,Jh],[Jr,Ja,Jc,Jd,Jb,Jo,Jh],[Jr,Ja,Jc,Jg,Je,Jb,Jf],[Jr,Ja,Jc,Jg,Jb,Jf,Jh],[Jr,Ja,Jc,Jb,Jo,Jh],[KV,Js,Ja,Jc,Jd,Je,Jb,Jf],[KV,Js,Ja,Jc,Jd,Jb,Jf,Jh],[KV,Ja,Jc,Jd,Jb,Jf,Jh],[Ji,Kk,Ja,Jc,Jd,Jb,Jf],[Ji,Js,Ja,Jc,Jd,Je,Jb,Jf],[Ji,Js,Ja,Jc,Jd,Jb,Jf,Jh],[Ji,Jk,Ja,Jc,Je,Jb,Jf],[Ji,Jp,Jd,Jg,Je,Jb,Jf],[Ji,Ja,Jl,Jc,Jb,Jf,Jh],[Ji,Ja,Jt,Jc,Jd,Jb,Jf,Jh],[Ji,Ja,Jc,Kx,Jd,Jb,Jf,Jn],[Ji,Ja,Jc,JJ,Jd,Jb,Jf],[Ji,Ja,Jc,Ju,Jb,Jf,Jh],[Ji,Ja,Jc,Jd,Jg,Jb,Jf,Jh],[Ji,Ja,Jc,Jd,Je,Jb,Jf,Qz],[Ji,Ja,Jc,Jd,Je,Jb,Jf,JB],[Ji,Ja,Jc,Jd,Je,Jb,Jf,Jq],[Ji,Ja,Jc,Jd,Je,Jb,JB],[Ji,Ja,Jc,Jd,Je,Jb,JC,Jn],[Ji,Ja,Jc,Jd,Je,Jb,JC,Jq],[Ji,Ja,Jc,Jd,Je,Jb,Jn,Jh],[Ji,Ja,Jc,Jd,J4,Jb,Jf],[Ji,Ja,Jc,Jd,J5,Jb,Jf,Jn],[Ji,Ja,Jc,Jd,Jb,Jf,KK],[Ji,Ja,Jc,Jd,Jb,Jf,JY],[Ji,Ja,Jc,Jd,Jb,JC,Jh],[Ji,Ja,Jc,Jd,Jb,JC,JY],[Ji,Ja,Jc,Jd,Jb,Jn,Jh],[Ji,Ja,Jc,Jd,Jb,Jo,Jh],[Ji,Ja,Jd,Jg,Je,Jb,Jf,Jn],[Ji,Ja,Jd,Jg,Je,Jb,Jf,Jq],[Ji,Ja,Jd,Jg,Jb,Jf,Jh],[J8,Ja,Jt,Jc,Jd,Jb,Jf,Jh],[J8,Ja,Jc,Jd,Jb,Jf,Jh],[Kk,Ja,Jc,Jd,Jb,Jf],[KW,Ja,Jc,Jd,Jg,Je,Jb,Jf],[KW,Ja,Jd,Jg,Je,Jb,Jf],[JA,Ja,0xcc00cc00cf00cf00,Jc,Jd,Jb,Jf],[JA,Ja,Jc,Jd,Jg,Je,Jb,Jf],[JA,Ja,Jc,Jd,Je,Jb,JC],[JA,Ja,Jc,Jd,Je,Jb,Jh],[JA,Ja,Jc,Jd,0xff33ff33ff30ff30,Jb,Jf],[JA,Ja,Jc,Jd,Jb,Jo,Jh],[JA,Ja,Jc,Jd,Jb,Jh],[JA,Ja,Jd,Jg,Je,Jb,Jf],[JA,Ja,Jd,Jg,Je,Jb,Jf,Jq],[Js,Ja,Jt,Jc,Jd,Jb,Jf],[Js,Ja,Jc,Ju,Jd,Jb,Jf],[Js,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Js,Ja,Jc,Jd,Jg,Jb,Jf,Jh],[Js,Ja,Jc,Jd,Jb,Jn,Jh],[Js,Ja,Jc,Jd,Jb,Jo,Jh],[Js,Ja,Jd,Jg,Je,Jb,Jf],[Js,Ja,Jd,Jg,Jb,Jf,Jh],[Js,Ja,Jd,Jb,Jn,Jh],[Jk,Ja,Jl,Jg,Je,Jb,Jf],[Jk,Ja,Jl,Je,Jb,Jf],[Jk,Ja,Jc,Jd,Je,Jb,Jf],[Jk,Ja,Jc,Jg,Je,Jb,Jf],[Jk,Ja,Jc,Je,Jb,Jf],[Jk,Ja,Jd,Jg,Je,Jb,Jf],[Jk,Ja,Jd,Je,Jb,Jf],[Jk,Ja,Jg,Je,Jb,Jf],[Ka,Ja,Jc,Jd,Je,Jb,Jf],[Ka,Ja,Jc,Jd,Jb,Jf,Jh],[Jp,Jl,Jc,Jg,Je,Jb,Jf],[Jp,Jl,Jd,Jg,Je,Jb,Jf],[Jp,Jl,Jg,Je,Jb,Jf],[Jp,Jc,Jd,Jg,Je,Km,Jb,Jf],[Jp,Jc,Jd,Jg,Je,Jm,Jb,Jf],[Jp,Jc,Jd,Jg,Je,Kn,Jb,Jf],[Jp,Jc,Jd,Jg,Je,Jb,Jf,Jn],[Jp,Jc,Jd,Jg,Je,Jb,Jf,Jo],[Jp,Jc,Jd,Jg,Je,Jb,Jf,Jq],[Jp,Jc,Jd,Jg,Je,Jb,Jf,Jh],[Jp,Jc,Jd,Jg,Jb,Jf,Jh],[Ke,Jc,Jd,Jg,Je,Jb,Jf,Jq],[Ja,Kv,Jc,Jd,Jb,Jf,Jh],[Ja,Jl,Jc,Jd,Jg,Jb,Jf,Jh],[Ja,Jl,Jc,Jd,Je,Jb,Jf,Jq]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 391) (nx := stop_x_6) (decHints stop_P 2322 [0xb313095f16b582df,0xdf9b170101eb1dfa,0x80fbb4cbbf1f4bb1,0x01ab1bf031ff1f40,0xbbb01c1df15b1701,0x02f3fb312f3be1f2,0xdf2b21066f12f2b0,0xf17bce0df1cb1be0,0xb68f9b45fcb1be0d,0xffc2b6b51f48dfd2,0x33f22ffc00f7d338,0x2b41ffc86f6dbb9b,0xb90f9c55f43cb303,0xe1f2b4fc3ba60df8,0x341f2b6b90f3b2b0,0x049bfc3dd3b0b3cb,0xb42f9cab1df34cb4,0xb1df9b3fc4b60df8,0x422f9b5b42f49b0b,0xdfbcfcbb3d40b4cb,0x84f32f8b140dfea0,0xdf3db60df3ddd94f,0xfd3b5e0df8bdda60,0x400f13f332f3b2b4,0x386f76fbb84f49b3,0xdf94fdf0dfcb9cbb,0xdf374fed61fcb440,0xf408d90f2b0cb440,0x3b2b02b62b051f42,0x0d2b0a0f362b030d,0xf49b09b69b26fb0f,0xf4052fbb69b0bbb4,0x0b026704060a4fb4,0x703060a602b600b1,0x0a609b600b10b056,0xf21a60762f608b0b,0x050619c217b3742d,0xf2a3f065063cca27,0x70206172fc0fcc64,0x5cd1df062062cca5,0xb528b171f1dcc64f,0xfacc10f760df96f8,0x0df18f0b8b528b16,0x4f28fd0f81fa6f76,0x52023f760dfa30f6,0x630df64f630dfcca,0x82f760dfccaccacc,0xc7fcc64f630df520,0x1d64f91f630df30f,0xf630dfac0f64f2da,0xb32c5f60a3267a64,0x3fb34b505a3b92f2,0x6e1f355f3b02b40f,0x0df0a3267a33f32b,0x1a2fc4fdb3c5f246,0xf12bb6f17b57f1df,0x4c9f9f1df3138f1d,0xf50feaf5307fb9f2,0xfc6fbf1df3b2f443,0x2f16b4df1df2b522,0xf17b3b70dfff1dfb,0x52f515102df80f58,0x50f2b1df302df99f,0x402df12b48f53c6f,0x4502df19bc2f17b2,0xb241fe0f702df47b,0x2df43f16b4902df9,0x2fcaf17b4c70dfb0,0x98fa0f21b2d02df0,0xa1f24e0f50ff02df,0x50f1512df7b9b35f,0xf9b51544f505a5fc,0x8fb1f12b5470122d,0x4f88fdafb1f4e6f7,0x0505a5e4fd2fbb0d,0xa5a50df5a50df515,0xfcb0dfc1f5250505,0xf2512df1a50df5d6,0x90df402df9b1d02d,0xdf0cb02df702df19,0x0dfec6d98f17b502,0x03dd60f11e0df11e,0x2505a3032b23bcb3,0xf240a2bc4f53f4f5,0xb70f6f3dbd6f162d,0x62df15f88f3bfb7f,0xb62dffb505382df9,0x72dfcb35305fa1f5,0x0f3be50df962dfae,0x3540470d1f3f0f25,0xb551f07f34040170,0xa0dfd1f417b8b702,0x25fd4f16b06b703c,0xfc8fd4f17b6b8b70,0xb101b70df71013a8,0xfb8f31b70df417b5,0xb1d2fa62df670731,0xb1025fdaf1606072,0x50b3ba4f5256105e,0xb315fc2f5fb85fb0,0x5f523fb56505a3b2,0x5036be72df3b2b32,0x3b2b3d1fe0fb62df,0xcafb62df563f72df,0x5033c5ab3b2b3c8f,0x3bd1f56b43fc62df,0xbd1f6babf0f20405,0x2df05f025f40f6ba,0xff0f46b3bd62dfe6,0x1ff4fe4f78fd1fb2,0xf3bcbdba2ff6f6bc,0xfb1f17b3bcbf0fb1,0x82df50b3cb353f63,0xa5363f50f53b60f3,0x1df161df162df240,0x030bfaf061df3b36,0x5373f523fb54b505,0x55f2b26f62b061df,0x2b21202a2526f45f,0x65f1a1b21260a10b,0xf2ba128a0dffc0df,0x101f6b7019b2122d,0xff8f01f5a1df3e8f,0x03b09f17f3075fd8,0x0ba8b18b733bf737,0x3703b2bf101f3b01,0xbf39f7074bf71df0,0x30730170717017f4,0x2df0303ab3f71df0,0xd36b036b3b030386,0x71dfc71dff71df09,0x6b3b03b03b490dfb,0x9f09fe8f49f2bf30,0xbf037f6be2f19f02,0x01f385f3b0b01b30,0x27f3b0cb49f4bf31,0x081df281df0271df,0x2950df20202a2513,0x59f20202a25950df,0xf2ab0df26bfab0df,0x1d352df21d4c252d,0x1df28f80df460df0,0xf460df9d7bf69f19,0xdf6bfc4fcbfabf9b,0x28391df8bfbbff81,0xb5f061dfbb24bc0f,0xf260a1293f49da5f,0xfabf2600b8ba3211,0x0df0b5f860dfe91d,0x091f062df30a3f46,0x9fd91dfa5f09d09d,0x5f0bfbbf0f81df65,0x20404b2d240f09da,0xbfa81df0a2fe91df,0xfa1b2109d93f0468,0x2150dfb90df83f11,0x323860dfa11fa11f,0x5f11f860dfa052df,0x50dfb90dfd81dfab,0xa9bf860dfd91df21,0x91df860df0dbfcbf,0xf292f011f150dfac,0x391dfb81df93f072,0xf9b451af60a2567a,0xbfbb4c44b202a479,0xb1dfbbab1df409be,0x0a2567a38fbb9b6b,0xa1df9b41af5360df,0x102df5512df189f3,0xdf1990df7f1df2b1,0xb8f1df0cff1dfbf1,0xf1fd0dfec7d99f17,0x4cb2023da9f1fd0d,0xf4eb3252df60a2b5,0xcf4c74c706bf7a1d,0x2482dfa52dfd8f41,0xdf48fbbc52df4c20,0xbf4320202abb28a1,0xfa082dfcb9b89f2f,0x57f50f4f50dfa52d,0x017042303704b3f3,0xb709b28dc9f34303,0x012aa0dfb3f317b8,0xf17b6b101c70df71,0xb7066f0cf341c70d,0xb8b7047f75f15b05,0xa1df1b1df75f17b5,0xb117fb52df67072b,0xb0f2326102db1019,0x020b47ff8f460607,0xb21cfb6fbb4c824c,0x47f4524c26202a49,0xdf2045b082df49b2,0xf49b25bb3fc6fc52,0x58fc52df26bb182d,0x57f04b09b241b1df,0xfebf5babb3f5b3ab,0x2dfe52df8a1df047,0xdf5b43f57f35b4d5,0xfe8fb3f33a1df7a1,0x2ab4eb5b59ffbf09,0xb3fb2ff52df2043c,0xb4cb57f01f4cb25b,0xcb23b1df2cf01f17,0x0f24a9f482df20b2,0x3252df60a2bb2cf5,0xfd9f36b1df48b1df,0x24c24b202020b469,0x69b6b1df29b1df43,0xb26f68fab1df426f,0xcb1df1a951560a10,0x79ba153a0df7c0df,0x18b4748c1df74740,0x0d5f1b1f4010ba8b,0x7044bc3f05bbb704,0x04170d2fe5f3c1df,0xbbc3f040bb074017,0xb0405b04952df040,0xdf4cfc3f0ad45b45,0x405b4040090df4c1,0xdf5be4f78f67fd5f,0xf05cfbbdb1df02c1,0xf40b094b81dfa81d,0xb67fe5f41b1fbb3c,0xdf0271df0c1df40c,0xdf31d501bb6cfcc1,0x0f5f06fd3f3ad6b1,0x62df5c0ffb162df5,0x38390df360dfc0f2,0xacf2af161dfdd1df,0xdf8cf89fd6f0e1df,0xad8d1df5fd1df360,0x0a15877f9cf360df,0xf5600b8ba4521f56,0xdf02afd3f960dfbc,0x91f5ebf0cd1df360,0x303a1dfbcf50304b,0xdf20ad8cf19f06f0,0xff5f0ad0ad02df62,0xcf6f5fdb1dfc1fe3,0xf21fa9510ad77f09,0x21f5350dfc90dff9,0x2df452960dfa21fa,0xfad3f21f960dfa15,0xe3f5350dfc90df0a,0xdf0e1dfaacf960df,0xfa1e1df960df04e1,0x071f579f021f350d,0x2df21fd1dfe2f06f,0x2df842df18c9c1b4,0xf17bcd5e1df1cb94,0x0c712df18cdc112d,0x04f3de1df18c2b21,0xe1df2bccf21cd61f,0x0cee1dfce1df18c9,0xf2329cd8ccdae1df,0x8c0b1013ed2b0f1d,0xf18c9b218c14b101,0xf1df18c2b514902d,0xf3f15c1fd9f1df3d,0xf18cdc212df17bcd,0x1df18c2b510c812d,0x198c113faf1df3ef,0x18c1f1df2b202df5,0xf1df0c002dfcf1df,0x02df5351bcd8ccd4,0x7e1df15c1300f2b3,0xf18cdc312df17bcd,0x2df18c9b210c912d,0xdf9cd76f602df4a0,0xf1df9be02df21512,0x0cc02df802df18c2,0xf2429cd8ccd5f1df,0xdf1cdbb86f9bf02d,0xc3f1dfdcd12df012,0xdf0cc12df612df18,0x2df1cd8c87fcd6f1,0x8c0ca12df18cdc41,0xc74fe12dfb12dfdc,0x25fa0df2025108c0,0xfa0df2fa0df622df,0x5722df25024b2540,0xdff3f103f1fa0df2,0x4ff22df103f2cb22,0xdf103f132f822df3,0xdf103f2cc22df7e1,0xc184f922df34f032,0xe1df1b80df03f2ce,0xf103f2ca22df87f5,0x03f2cdcf134fe22d,0x232df2c34f132df1,0xf603f34f94f332df,0xc22df67065f1b22d,0xcfcd0df670cb1df1,0x2df4b7165fcb1dfd,0xf4732df8b085f1f2,0x832df8b03cf1032d,0x3cf132dfad0df16f,0x4b03f932df8b185f,0xb70783ff9f1232df,0x2df8b16fbc96f018,0xf60f332df922df82,0xb732dfa9ff50dfa9,0x0fe50df0af432df8,0x1df532df8b832df6,0x0632df8b0932dfd8,0xfa32dfc60dfbc18f,0xb32df8b7b27f0c1d,0xdf4043044b44c0df,0x3c32df254b202c80,0xdf9f1df40b0df2bb,0x32df242df438b282,0xb122df17bd32df3f,0x000036e0dfd32dfc]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[Ja,Jl,Jc,Jd,Jb,JV,Jh],[Ja,Jl,Jc,Jd,Jb,Jn,Jh],[Ja,Jl,Jc,Jd,Jb,Jo,Jh],[Ja,Jl,Jc,Jg,Je,Jb,Jf,Jo],[Ja,Jl,Jc,Jg,Je,Jb,Jf,Jq],[Ja,Jl,Jc,Jg,Jb,Jf,Jh],[Ja,Jl,Jd,Jg,Je,Jb,Jf,Jn],[Ja,Jl,Jd,Jg,Je,Jb,Jf,Jq],[Ja,Jl,Jd,Jg,Jb,Jf,Jh],[Ja,Jl,Jg,Je,Qn,Jb,Jf],[Ja,Jl,Jg,Je,Km,Jb,Jf],[Ja,Jl,Jg,Je,Jm,Jb,Jf],[Ja,Jl,Jg,Je,Kn,Jb,Jf],[Ja,Jl,Jg,Je,Jb,Jf,JV],[Ja,Jl,Jg,Je,Jb,Jf,Jn],[Ja,Jl,Jg,Je,Jb,Jf,Jo],[Ja,Jl,Jg,Je,Jb,Jf,Jq],[Ja,Jl,Jg,Je,Jb,Jf,Jh],[Ja,Jl,Jg,Jb,Jf,Jh],[Ja,KY,Jc,Jd,Jb,Jf,Jh],[Ja,KZ,Jc,Jd,Jb,Jf,Jh],[Ja,QU,Jd,Jg,Je,Jb,Jf],[Ja,Qd,Jc,Jd,Je,Jb,Jo],[Ja,Qe,Jc,Jd,Jb,Jo,Jh],[Ja,Qe,Jd,Jg,Je,Jb,Jf],[Ja,Jt,Jc,Jd,J3,Jb,Jf,Jh],[Ja,Jt,Jc,Jd,Jg,Jb,Jf,Jh],[Ja,Jt,Jc,Jd,Je,Jb,Jo],[Ja,Jt,Jc,Jd,Jb,Ks,Jh],[Ja,Jt,Jc,Jd,Jb,Jn,Jh],[Ja,Jt,Jc,Jd,Jb,Jo,Jh],[Ja,Jt,Jd,Jg,Je,Jb,Jf],[Ja,Jt,Jd,Jg,Jb,Jf,Jh],[Ja,Jt,Jd,Jb,Jn,Jh],[Ja,Jc,Kx,K2,Jd,Jb],[Ja,Jc,Kx,Jd,Jb,JC],[Ja,Jc,K2,Jd,J5,Jb],[Ja,Jc,JJ,Jd,Je,Jb,Jf],[Ja,Jc,JJ,Jd,Jb,Jf],[Ja,Jc,JJ,Jd,Jb,Jf,Jh],[Ja,Jc,Qh,Jd,Je,Jb,Jf],[Ja,Jc,Qh,Jd,Jb,Jf,Jh],[Ja,Jc,QZ,Jg,Je,Jb,Jf],[Ja,Jc,Qk,Jd,Je,Jb,Jn],[Ja,Jc,Ql,Jd,Jb,Jn,Jh],[Ja,Jc,Ql,Jg,Je,Jb,Jf],[Ja,Jc,Ju,Jd,J2,Jb,Jf,Jh],[Ja,Jc,Ju,Jd,Jg,Jb,Jf,Jh],[Ja,Jc,Ju,Jd,Je,Jb,Jn],[Ja,Jc,Ju,Jd,Jb,Jn,Jh],[Ja,Jc,Ju,Jd,Jb,Kt,Jh],[Ja,Jc,Ju,Jd,Jb,Jo,Jh],[Ja,Jc,Ju,Jg,Je,Jb,Jf],[Ja,Jc,Ju,Jg,Jb,Jf,Jh],[Ja,Jc,Ju,Jb,Jo,Jh],[Ja,Jc,Jd,Kz,K4,Jb],[Ja,Jc,Jd,Kz,Jb,JB],[Ja,Jc,Jd,K4,J4,Jb],[Ja,Jc,Jd,JK,Je,Jb,Jf],[Ja,Jc,Jd,JK,Jb,Jf],[Ja,Jc,Jd,JK,Jb,Jf,Jh],[Ja,Jc,Jd,Qm,Je,Jb,Jf],[Ja,Jc,Jd,Qm,Jb,Jf,Jh],[Ja,Jc,Jd,JQ,Jg,Jb,Jf,Jh],[Ja,Jc,Jd,JQ,Je,Jb,Jf],[Ja,Jc,Jd,JQ,Jb,Jf,Jh],[Ja,Jc,Jd,J2,Je,Jb,Jf],[Ja,Jc,Jd,J2,Jb,Jf,Jh],[Ja,Jc,Jd,J3,Je,Jb,Jf],[Ja,Jc,Jd,J3,Jb,Jf,Jh],[Ja,Jc,Jd,Jg,Je,JD,Jf],[Ja,Jc,Jd,Jg,Je,JD,Jf,Jq],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Qz],[Ja,Jc,Jd,Jg,Je,Jb,Jf,QA],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Q6],[Ja,Jc,Jd,Jg,Je,Jb,Jf,JB],[Ja,Jc,Jd,Jg,Je,Jb,Jf,JC],[Ja,Jc,Jd,Jg,Je,Jb,Jf,JV],[Ja,Jc,Jd,Jg,Je,Jb,JB],[Ja,Jc,Jd,Jg,Je,Jb,JC],[Ja,Jc,Jd,Jg,Je,Jb,Jn,Jh],[Ja,Jc,Jd,Jg,Je,Jb,Jo,Jh],[Ja,Jc,Jd,Jg,Je,Jb,Jq,Jh],[Ja,Jc,Jd,Jg,J4,Jb,Jf],[Ja,Jc,Jd,Jg,J5,Jb,Jf],[Ja,Jc,Jd,Jg,Jb,Jn,Jh],[Ja,Jc,Jd,Jg,Jb,Jo,Jh],[Ja,Jc,Jd,Jg,Jb,Jq,Jh],[Ja,Jc,Jd,Je,Jb,0xffffffffcc0ccc0c],[Ja,Jc,Jd,Je,Jb,0xfffffffff030f030],[Ja,Jc,Jd,J4,Jb,JB],[Ja,Jc,Jd,J5,Jb,JC],[Ja,Jc,Jd,Jb,JB,Jh],[Ja,Jc,Jd,Jb,JB,JX],[Ja,Jc,Jd,Jb,JC,Jh],[Ja,Jc,Jd,Jb,JC,JY],[Ja,Jc,Jd,Jb,JV,Jh],[Ja,Jc,Jd,Jb,Jq,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 391) (nx := stop_x_6) (decHints stop_P 1246 [0x2df254bbb34582df,0x2df56b55b33b23c4,0x3bd32df54d42df24,0xdff32df25b26b245,0x1df3b2bbd32dfe42,0x7b3bf32df41cb1df,0x42df4222dfef1df1,0x5822df3b5ce32df0,0xdfcb52302dfaf1df,0x02df453042df5d42,0xf17b4242df31cb19,0xf342df3322dfa02d,0x2df2922df45c142d,0xe42dfcb23f02df60,0xdfa22df2bb342df2,0x9c22c21112df2cf0,0x9e0dfb22df32b232,0x329c29b9c1212df2,0xf28e0dfc22df32b2,0xb2329c22b9c1312d,0xb80df23f0dfdcf39,0xf12df412df23f0df,0x62f2329c2af0df21,0xcb1712df434e22df,0x2df32b2c42df3231,0x4cb1812df3b33bf2,0x032df32b2d42df35,0xf423cb1912df4bb4,0xdf132dfbb2b2e42d,0x2dfb80df260dfa80,0x12dfde1dfa80dfa3,0x22df522df022df1a,0xa42dfcb1cb260df4,0x260df22b22bf42df,0x232df1542df642df,0x12df28b0df28b0df,0x2df9c29c622df29b,0xdf2b29c10f21cba4,0x0df060df332df8b0,0xfe12df0f1df04f8b,0x32df2c42dfcb060d,0x2dfcb060df722dfc,0x060dfa6f2442dff4,0x2df254b202033b9c,0x54b20250242b2305,0xa1917b9b25152df2,0x1df019b4b1026b9b,0x17b040405bbb011c,0x7f3e7f872df23419,0x1d03191df452df0d,0xd7f652df38b0b23b,0x01021d0309bfd3fa,0x1df872df30171e9f,0x54f5552dfad34b8b,0x1df972df57bf0305,0x307a1df652df569b,0x72df2f81df0306f0,0xf5f0d1df7cf040fa,0xf5f2c1dff4f752df,0x01917b391df8bf03,0xdf3c0df432dfd7f1,0x52df23c32df23280,0x7f752df3ad3fd7f5,0x7f0852dfcbfabfad,0x06c0df280df81fad,0x9f06f06d9f452df5,0xcbd790df427bbbf2,0x797bbbd4c790df94,0x4214f12026f926f6,0xdfbd2bd2a850df02,0xbd4c2bd24c24cb52,0xdf4214f414f414f2,0x2df20f2252df4770,0x0df35feaf482dfa5,0xc2bd4c2d52df4c77,0xf2420770dff52df4,0x52df2abb0df04214,0xbd4c1af2252df4ce,0xb2850df2a2120bd2,0x2420850df2024b20,0x52dfbb0df062df2a,0xb850df24c2024b23,0xb1017b2ba19b1b17,0xb06b30395f3b12b4,0xdd1df23141b17b03,0x2df07aff7f572df3,0xaf0b5acf4c0f0436,0xbc0f60b5fa662df7,0xdf3017581df01017,0x04fbf462dfebf472,0x681df5bffd1df8cf,0xf572df2a5f37fa5f,0xd1df040562df361d,0x672df20208f9d468,0xcf040f6f662df73f,0x9f70df193f040269,0x0c0df532df7af101,0xdf23c32df23f70df,0x50e1df2afa7af462,0x62dfab5f7af562df,0xdff70dfd0fa7af07,0xcf0faf362df20ec0,0xdf3b57b93f0677f5,0xba90dffb70f1ba90,0x6f126f1717a90dff,0x50df053b524f1502,0xfba62df70f570fa7,0x24f3b570ffb570f5,0x0df3b524f3b24f3b,0xf382df962df5fba7,0xdfc62dffb2b1dfb9,0xfba70dfe21df5162,0x70df570ffb5d62df,0x0df053b524f5450a,0x5162dffbe62dfadb,0x515070f570ffbc5f,0xdf54b50b5750df5a,0xdff62df5a5450db0,0xfb5054b5262dfdb0,0xfb0df632df750df5,0xdf5a1e1df2a442df,0x0fa372dfc7f0bc91,0xf01e70df0b1017b3,0xdf2ae70dffb0dfc7,0x2df3cd1dfac7f072,0xf3e70dfa3fac7f17,0x70dfa30fc7f0272d,0x7f470dfa17bac7fe,0x472df2470df4040f,0x0dff7f672df3af7f,0x0dfaf7f0772df347,0xf570dfa17baf7f47,0xf20b3570df4040e7,0xe7fa72df3e7f972d,0xe7f0b72df3570dfa,0x80df8bae7f570dfa,0x2df142dfe32df8b3,0xfaa0df3b1df53f54,0x8bbc53fca0df3b1d,0x8b380dfd72df8bbc,0x1df6cf642df380df,0xb05cc72df4b08b08,0x30170400ba301703,0xac7f17742df600ba,0x0fe72df8b303b00b,0xf082df8b40400ba9,0x282df3013b00ba42,0x01311b4d0df5d101,0x2ff72df3014d0df7,0x014191d0df4d1011,0x1f182df4011d0df7,0xb14b7074bf154b0f,0xb14b7071e5f24b00,0xbf1e5fa42df16f00,0x0df6101bc14b7074,0xda3015d0dfa11b5d,0xfa5a192d0df61010,0x32df0b4fa4012d0d,0x42df35a0df9d0df7,0x8b57f5b57fd42df2,0xf32bfab3bcf652df,0xa0dfd91df462df49,0xb91f0072df8b0ab5,0xdf6d0df832df00b8,0x0fe42df4f32df0a0,0xf752df67f4d5fabf,0xdf662dfabf0f6be3,0x2df8b0ab0a0dfe91,0xf932df00b8b2d017,0xf16fb32dfd90df16,0x3ff42df342df042d,0x1dfd5f2cfb3f2cf6,0xf4e1df852df67fcc,0x49f281df2bf63fd1,0xf8bd90dfdbf762df,0x2dfd90df28f0372d,0x09701b00bd72dfc7,0x9fe72df3b0901097,0xff72df3b06b04b0c,0x082df2f71df0600c,0x182df204b05b007f,0x2282df306c3f0b8f,0x1fabd32df04b04b0,0x0004b06b05b0b3fd]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 304 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[202116108,Ja,Jc,Jd,Je,Jb,Jf],[808464432,Ja,Jc,Jd,Je,Jb,Jf],[3233857728,Ja,Jc,Jd,Je,Jb,Jf],[Kh,Ji,Ja,Jc,Jd,Je,Jb,Jf],[Kh,Ja,Jc,Qk,Jd,Je,Jb,Jf],[Kh,Ja,Jc,Jd,Q0,Je,Jb,Jf],[Kh,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Kh,Ja,Jc,Jd,Je,Jb,Jn],[Kh,Ja,Jc,Jd,Je,Jb,Jo],[Ki,Jj,Ja,Jc,Jd,Je,Jb,Jf],[Ki,Ja,Qd,Jc,Jd,Je,Jb,Jf],[Ki,Ja,Jc,QV,Jd,Je,Jb,Jf],[Ki,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Ki,Ja,Jc,Jd,Je,Jb,Jn],[Ki,Ja,Jc,Jd,Je,Jb,Jo],[Qo,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Qo,Ja,Jc,Jd,Je,Jb,Jf],[Jy,Jj,Ja,Jc,Jd,Jb,Jf],[Jy,Ji,Ja,Jc,Jd,Jb,Jf],[Jy,Ja,Jl,Jc,Jd,Jb,Jf],[Jy,Ja,Jc,Jd,Jg,Jb,Jf],[Qp,Ja,Jc,Jd,Je,Jb,Jf],[Qq,Ja,Jc,Jd,Je,Jb,Jf],[Qr,Ji,Ja,Jc,Jd,Je,Jb,Jf],[Qr,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Jv,Jj,Ja,Jc,Jd,Je,Jb,Jf],[Jv,Ja,Jc,Jd,Jg,Je,Jb,Jf],[JZ,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Jj,Ji,Ja,Jc,Jd,Je,Jb,Jf],[Jj,Ji,Ja,Jc,Je,Jb,Jf],[Jj,Ji,Ja,Jd,Je,Jb,Jf],[Jj,Ja,Jl,Jd,Je,Jb,Jf],[Jj,Ja,Jc,Jd,Kz,Jb,Jf],[Jj,Ja,Jc,Jd,K4,Je,Jb],[Jj,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Jj,Ja,Jc,Jd,Je,J4,Jb,Jf],[Jj,Ja,Jc,Jd,Je,Km,Jb,Jf],[Jj,Ja,Jc,Jd,Je,Jm,Jb,Jf],[Jj,Ja,Jc,Jd,Je,Jb,Jf,JB],[Jj,Ja,Jc,Jd,Je,Jb,Jf,Jn],[Jj,Ja,Jc,Jd,Je,Jb,Jf,Jo],[Jj,Ja,Jc,Jd,Je,Jb,Jf,Jh],[Jj,Ja,Jc,Jd,Je,Jb,JB],[Jj,Ja,Jc,Jd,J4,Jb,Jf],[Jj,Ja,Jc,Jd,Jb,Jf,Jh],[Jj,Ja,Jc,Jg,Je,Jb,Jf],[KT,Ja,Jc,Jd,Je,Jb,Jf],[Jz,Ja,Jc,Jd,Je,Jb,Jf],[Jz,Ja,Jc,Jd,Je,Jb,Jf,Jn],[Jr,Ja,Jc,Jd,Je,Jb,Jf],[Jr,Ja,Jc,Jd,Jb,Jf,Jh],[Ji,Ja,Jl,Jc,Je,Jb,Jf],[Ji,Ja,Jc,Kx,Jd,Jb,Jf],[Ji,Ja,Jc,K2,Jd,Je,Jb],[Ji,Ja,Jc,Jd,Jg,Je,Jb,Jf],[Ji,Ja,Jc,Jd,Je,J5,Jb,Jf],[Ji,Ja,Jc,Jd,Je,Km,Jb,Jf],[Ji,Ja,Jc,Jd,Je,Jm,Jb,Jf],[Ji,Ja,Jc,Jd,Je,Jb,Jf,JC],[Ji,Ja,Jc,Jd,Je,Jb,Jf,Jn],[Ji,Ja,Jc,Jd,Je,Jb,Jf,Jo],[Ji,Ja,Jc,Jd,Je,Jb,Jf,Jh],[Ji,Ja,Jc,Jd,Je,Jb,JC],[Ji,Ja,Jc,Jd,J5,Jb,Jf],[Ji,Ja,Jc,Jd,Jb,Jf,Jh],[Ji,Ja,Jd,Jg,Je,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 304) (nx := stop_x_7) (decHints stop_P 1778 [0xb1b81bab1b0e22df,0xd00b989ab0105d00,0xab1091b05b1b0904,0x15b71015b15b9b21,0xab15b1415b17b5b0,0x5b05b7017f1df010,0x15b1ab0ab0109101,0xb4b101ab18b5cbca,0x014b017018b11b17,0x01b04b7f1df07cab,0x31f0104d0904b80f,0x16b16b2b51ab105b,0xb16b17b6b016b710,0x6b709bcf0910ab16,0xab010208b1b10102,0xab18b5cbca16b101,0x17018b1917b4b101,0x05d04b1b0ab014b0,0x4b04bbcf66f04b01,0xcbca14b10912f090,0x17b5c0df01ab18b5,0xc0dfab018b0170fc,0xb0ab0104b0ab0ab5,0xdf6bfafe21dfdb0a,0x3a60df4b34b3ba60,0xf8d6b0b61f3d3c7d,0xa60df3ba60df3b94,0xd6d61f3d7d2b6b3b,0x1dff71dfeb6b51fd,0xf4b44b4b60df5be9,0x3ced40b00ffdb60d,0xdf4b60df90f13f5b,0x6d00ffded45b4b60,0x5e0df3cac5b51fdd,0xbdf0df5e0dfdf0df,0xed46b7d3b580df43,0xf74f86f3c580df5b,0x0bbb3ed47d384f32,0xfd80df76f140dfab,0x4f86f8beb0df140d,0x0ffd61f3d84f32f7,0xdabeb0df00f5bfd0,0x0dfabeb0df61f6b3,0x04b606960b60abeb,0x0860760752fa4f2b,0x2f9b04b60b64b606,0x10b108607607b4f6,0xb6102eb014a81df2,0xdf1bc5caeb1eb217,0xb11b17b61018b412,0x10ba301bc010b010,0x6105db01398f510b,0xf1bc5cadb1db517b,0xa1917b61018b512d,0xa0b10ba401bc010b,0x61018b612df1bc5c,0x601bc010b071f17b,0xeb1191df22cf10ba,0x5bd81dfb81df144f,0xfe6f144fdb107f51,0x9b2e0f1944f16bf6,0x144f2b51458f144f,0x281df1b6d92f333f,0x2ba2f511be0f1d9f,0x28f3c4f40f144f2d,0x8f5351b3b44f157b,0x19b1df88f93dd2b3,0x4f48f9ba1f219e0f,0x7b9b6fbbb2fc6f14,0xf9bc2f2429444f12,0x7b1b5c1b4b1bbb51,0xd2f23293b9b0df12,0x71bc80df1bbb7d2b,0x1bd70df8db1b0b1b,0x1302dffb1b402df7,0xdb48f1b3bd70dfdb,0xfb8fdb3b1f1d70df,0xab1b8b1b4b1bd70d,0x1b502df61b5d6b1b,0x57b6b16b302df70f,0x6b2b516bb6f1b6b1,0x0b1f12dfa192e0df,0xaba12df712df1aaf,0xf91baaf2e0df36f1,0x513f0f1aaf2b51e0,0x03dc1f360f1aaf2b,0xb57b6505db1ba506,0x535db52b52b25152,0xb01ba50652b5352b,0x525157b6505ac1bd,0x50652b535db5db51,0x57b6505db05db05a,0x52b1dbcaf51b5251,0x0712df3bb4f535db,0x4fc6f3b6b1b6af73,0xd32b25f3560f6b1f,0xab3b3db32b15f358,0x3b6b3c1b6b037303,0x2b5c8f35360f158f,0xf0a8f7abf0f40403,0xb060f6b0f4f6b7b1,0xff0f417b17b6b3b6,0x50f443f60f1b4133,0x2b52b53f05f6b16b,0x305db0b504b016b5,0xf501051b56b05db0,0x25157b53b5db602d,0xb05fdb5db68f51b5,0xf1b5ddb5db30f516,0x2df71b622df0a12d,0x1b5d6af5d6b6af40,0x53eaf16af2b51b2f,0x1b61b322f2bd1f53,0xb660dfdbf12df1b0,0xb502df61b622df01,0x1a1f1b3b660df157,0x5353a8f1660df2b5,0xb34b3b0342f2b15f,0xfc1f3cd2f3e50df4,0xf5822df25f6bab35,0x02dfd6f503815fd0,0xf3be50df3b702df8,0x3b5e50df6b3be50d,0xf38f92f35fc1fd2f,0x6b78fdaf5c8f6bc2,0x1bdb6b91f5e4f53f,0xfd4f2e0df1baaf5c,0xaaf2b51e0f1b3baa,0x61f2b35f535363f1,0x06068db892db0603,0x5f73f2b082060606,0x8db6068db361df24,0xb04b34b3b0db8602,0x0b65f708e8f07936,0xb03b03b6b5d1bf6b,0x1f55ff8f0bf36b03,0x66f6b70780f6b70e,0x30936b703b17fd8f,0x1b20f0680f75f030,0x9d81b1d96f4f1df2,0x0820606060970df8,0x89d01f30f37f85f2,0x9d8970df89d970df,0xf5f1df2d0fc0f060,0x970df8fd1df81f18,0x820606060e2f869d,0x271df91f39f27f20,0x0df19f829f970df8,0x9de2f8b71df95f97,0x7b0df127b95c94b9,0xf93ed2b5bf2321b4,0xdf98eb90b979c80d,0xee1df4c9ccf79870,0xf2d9eb4870df127b,0xdfeb4c681df1870d,0xb9ab98b94b9bb391,0x1dfbd90f1df694d5,0x8f95b127b5b15bee,0x11b0e0df25b9b212,0x2df19af0b1022dfa,0x0df46f1abb12df81,0x9af9b2e0f199af0e,0xf19af9b211b493f1,0xeb9a2060fd69f483,0x29b52129b27b6202,0x29b2429b242eb29b,0x202eb02eb020b206,0x2929b1eb252127b6,0x20652f242eb361df,0x27b6202ac9eb090b,0x9b242eb2eb212521,0x45b95af740812df4,0xf42483f5b17bf40f,0x49babf4213f49bbb,0xf73ab93f04b0bbeb,0xb07bf5b7681df09b,0x17b17b5b45b083f5,0x3f931415b58f93f3,0xa5f5b8bfe1f355f8,0x7404ab415b29b29b,0xf133f45b3c95b0bb,0x4b0bb9b2b5f42483,0xb02eb04020b20b20,0x2eb1f1df20102925,0xbfeb2eb252127b24,0xb01f29081df215b8,0x2df0b12df94deb2e,0xaf4d5b5afccf7972,0xf15af9b21c4f94d5,0x1f9bcbf24294f81d,0xfeb022df90969bbf,0x1df69722df09560d,0xa2f94560df127b0f,0x2949bf1560df9b21,0x4b40bbb0f9babf24,0xaba3f69ff50df4b2,0xa22dfbbf5b3c5bf2,0xdf6bf2028abf3bf2,0xdf4f50df2f1df3f1,0x5bf42f50df5b4f50,0xbc2f38f92fa3f69f,0xf5b4bf2581dfa5f5,0x9eb5b271df59f2b5,0xaf49f0e0df99af5c,0x5f19af9b21e0f949,0x0bb00f9ba3f2424c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[KW,Ja,Jc,Jd,Je,Jb,Jf],[JA,Ja,Jc,Jd,Je,Jb,Jf],[JA,Ja,Jc,Jd,Je,Jb,Jf,Jo],[Js,Ja,Jc,Jd,Je,Jb,Jf],[Js,Ja,Jc,Jd,Jb,Jf,Jh],[Jp,Jc,Jd,Jg,Je,Jb,Jf],[Ja,Jl,Jc,Jd,Jg,Je,Jb,Jf],[Ja,Jl,Jc,Jd,Je,Qn,Jb,Jf],[Ja,Jl,Jc,Jd,Je,Km,Jb,Jf],[Ja,Jl,Jc,Jd,Je,Jm,Jb,Jf],[Ja,Jl,Jc,Jd,Je,Jb,Jf,JV],[Ja,Jl,Jc,Jd,Je,Jb,Jf,Jn],[Ja,Jl,Jc,Jd,Je,Jb,Jf,Jo],[Ja,Jl,Jc,Jd,Je,Jb,Jf,Jh],[Ja,Jl,Jc,Jd,Jb,Jf,Jh],[Ja,Jl,Jc,Jg,Je,Jb,Jf],[Ja,Jl,Jd,Jg,Je,Jb,Jf],[Ja,Jl,Jg,Je,Jb,Jf],[Ja,0xcc0ccc0ccc0ccc0c,Jc,Jd,Je,Jb,Jf],[Ja,QU,Jc,Jd,Je,Jb,Jf],[Ja,Qd,Jc,Jd,Je,Jb,Jf],[Ja,Qe,Jc,Jd,Je,Jb,Jf],[Ja,Qe,Jc,Jd,Je,Jb,Jf,Jo],[Ja,Jt,Jc,Jd,Je,Jb,Jf],[Ja,Jt,Jc,Jd,Jb,Jf,Jh],[Ja,Jc,QV,Jd,Je,Jb,Jf],[Ja,Jc,JF,Jd,Je,Jb,Jf],[Ja,Jc,0xf030f030f030f030,Jd,Je,Jb,Jf],[Ja,Jc,QZ,Jd,Je,Jb,Jf],[Ja,Jc,Qk,Jd,Je,Jb,Jf],[Ja,Jc,Ql,Jd,Je,Jb,Jf],[Ja,Jc,Ql,Jd,Je,Jb,Jf,Jn],[Ja,Jc,Ju,Jd,Je,Jb,Jf],[Ja,Jc,Ju,Jd,Jb,Jf,Jh],[Ja,Jc,Jd,Q0,Je,Jb,Jf],[Ja,Jc,Jd,0xf0fcf0fcf0fcf0fc,Je,Jb,Jf],[Ja,Jc,Jd,Jg,Je,Km,Jb,Jf],[Ja,Jc,Jd,Jg,Je,Jm,Jb,Jf],[Ja,Jc,Jd,Jg,Je,Kn,Jb,Jf],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Jn],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Jo],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Jq],[Ja,Jc,Jd,Jg,Je,Jb,Jf,Jh],[Ja,Jc,Jd,Jg,Jb,Jf,Jh],[Ja,Jc,Jd,Je,Jb,Jf,Qz],[Ja,Jc,Jd,Je,Jb,Jf,QA],[Ja,Jc,Jd,Je,Jb,Jf,JB],[Ja,Jc,Jd,Je,Jb,Jf,JC],[Ja,Jc,Jd,Je,Jb,Jf,JV],[Ja,Jc,Jd,Je,Jb,Jf,Jq],[Ja,Jc,Jd,Je,Jb,JB],[Ja,Jc,Jd,Je,Jb,JC],[Ja,Jc,Jd,Je,Jb,Jn,Jh],[Ja,Jc,Jd,Je,Jb,Jo,Jh],[Ja,Jc,Jd,J4,Jb,Jf],[Ja,Jc,Jd,J5,Jb,Jf],[Ja,Jc,Jd,Jb,Jn,Jh],[Ja,Jc,Jd,Jb,Jo,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 304) (nx := stop_x_7) (decHints stop_P 1687 [0x8eb895eb060e22df,0x87c0df0605060606,0x058ebcaf79fdbf50,0xb44b40eb86068eb6,0x7085a1df07945b04,0x5b4d3a1df5b0bebf,0x8a1df89f45b04040,0x0431f5b70750f43f,0x407a1df99f12f5b7,0xf0404045b1b45b70,0xdf59c71df0612fa9,0xf8adbaf91d23f902,0x08c90df0605060ba,0xd081df68fb3fc9f5,0x60ad8baf8adbaf8a,0x82fa02df53bf2bf0,0x86adbaf80e1df81f,0xcf50860605060b9f,0xfbaf4bf78f1b1df0,0x7fbafb9f82b1df1c,0xdfbcec1adba1df84,0xeb1dfdb1df18b3e0,0x149f46f49fd4f3cf,0x1df13e0dfbc0c1df,0xc1df1d4f36f18b3c,0x8b4c1df13e0dfbc1,0xb03fbc0102c1dfbc,0x5f5cfbc8b0104cf8,0xf17bec8af18b76fd,0xb8b912df15c0ba2c,0xb5140af15c9b2191,0xf15c2b213e9f15c2,0x122b06086f6cf3e5,0xac2506f256029c95,0xceb5122b0622b232,0x2b1af25602db21ba,0x5129b0622b232ac2,0x258cf25602eb2029,0x937043b349b232ac,0xc1df3241b9cf93cb,0x7035b3b33bbb2b2c,0x12af0af36b31b3c3,0xbb432b267f353e5f,0x9f5b493cbb7046b4,0x7cf42bbe5f177f9e,0xb242ac204b0bb2b2,0xc02ac03020b25127,0xdf2bb1df50102923,0xf0b0df2b2ac25dd1,0x3b8b0df0b0df8b0d,0xf3b20b0df4d60df4,0xcd60df5b5bf26bd2,0x0c3f2c22dfcc1df3,0x3ff9f6cfcb1df503,0xd60df5bf2d2facfd,0x7cf3cd60df567f3c,0xcdb1dfecacd60df2,0x1b9d9f6b1df1bec5,0x51cb2af1b5c9c1af,0x9f53530d1df15c2b,0x5ceb1dfec374f2bf,0x91b9b1df8b1df9ec,0xb21cb77f95c9c8cf,0x9bd3f2424f5f15c9,0xdfec5c3cfecbb32f,0xc06f9ab1df57f3b1,0x8d1df9ccb9cf95c9,0x5cfccd1dfcb5c71f,0xccb84facfdd1df9c,0xb0b1b3b81604b1b5,0xb1b422df71b81b8d,0x83018db861b891b4,0x06891ac0816060db,0x830183ac1e1df1b6,0xb1b6b011b04b10ac,0x5d1b6b0b1b81b6b0,0xb7016b1b71b91b6b,0x0df011b04b1bbcf6,0xc190df707913c019,0x5bb7013c4e1df1b3,0xf04045b403c0403c,0x12df1b54f81606e3,0x54f090df81b54f90,0x90df854f1b004f1b,0x090df87e1df54f80,0xc3f30860603b6060,0x1dfd0f112df5e1df,0x6c87f54f8d91dfc9,0xce1dff3f5b9f854f,0x9e1df54f581dfdaf,0xe1df54fb9f8de1df,0x04b101090df19f8a,0x79198be80df014b1,0x078b1b1abe80df70,0xe80df701abe80df7,0x8160601abe80dfab,0x6891b10b60689190,0x904b9180b8601860,0x18eb821b91b0b908,0x84b9522df7989840,0xac08904b918eb869,0x06840186f1df91b1,0x5b0904b918ac8486,0x1df5b7011b91b0b1,0x795b4d95b0b9897f,0xc590df0904b915b9,0x0737019f1df91b13,0x303c23c23c590df7,0x8f1df03016b303c0,0x1be02df908904b91,0x08f8490df8002df9,0x08f490df898cf1df,0x06040490df808f98,0xfaf1dfc3f2084606,0xbf161df061dff02d,0x9fe4f102dfbf1df3,0xba1df8df1df08f85,0x2f808f6cef1df08f,0xf8202dfff1df08fe,0x4b104b101490dfe2,0xab11bab1b0290df0,0xf707ab290df70191,0xab290df707ab290d,0x1b0860601ab290df,0x0686018910b11b0b,0xdf0c1df00b860686,0xb251af259a0dfed0,0xf73f6f1dfa150b10,0x69a0df0ba0ba0b45,0xa4fa8b9a0df0ba60,0x4a0df8d0df1c1df0,0xbf1e1dfa1258cf25,0x0ba0ba0b10b579fd,0x4a0df0ba6064a0df,0xd0df2c1df062fa8b,0x90dfdd0dfa30dfad,0xdbfa0b258d1df25f,0xa0b45f73fa0b579f,0x0df0ba606f90df0b,0xdf3c1df072fa8bf9,0xaf3bd0df7a0dfbd0,0xb1ab93f5b93f2af0,0x30bf1ab9f1df3138,0xb01ab7a0df707f8f,0xb122dfc12dfab01a,0xc1df017a0dfa0ba0,0x7d0df2a0df7d0df4,0xe1df41f0f77f4e9f,0xf6b8a1df489f1ab4,0xb2a0df7078b1abf0,0xdfd12dfab01ab01a,0x012a0dfa0ba0b222,0x0dfe90dfc60df4cf,0xd1dfc60df8c1dfa3,0xfc5f63fcd1dff5f0,0xa1dffbf89f1c5f83,0xf8f09f0bf63f60f8,0xdfab01abe90df707,0xdfa0ba0b322dfe12,0xf01212df312dfe90,0x5ea0df56fea0df5c,0x2df0ba0b25dd1df2,0x5b3fc9f04fa1abc1,0xdfa1abd12df0ba0b,0x6f0ba0b37f85f002,0x2dfa1ab0e12df4b5,0x6f8b0b56f1d10fc0,0xd80dfd5fea0df0b5,0x6cfea0df56fea0df,0xf35fc1facfd3ff9f,0x56fa3f5b69fa3f69,0xace1dff3f122dfab,0x35f6bc1f1b1df0cf,0xfbf1df222dfab56f,0xab56f39f27fa102d,0x2dfb02dfdcf322df,0x300b56f81fa6fad0,0xb01b70a81df412df,0xf404b08609067600,0x7601b067098f512d,0x2df304b084b00b09,0x4b06b01b0b81df71,0xf822df06b06b06b0,0xe6f812df400b0894,0xb05b0905b05b05b0,0x300b0890fa22df04,0x04b01b01b04912df,0xff2fc22df04b0909,0xab083f60fe5fc60d,0xf4bdcf06b0ab05b0,0x2df1b06af5d0e90d,0xb01b6af70d81dfa1,0x2df1bf06b6af7076,0x12df905af4d41f92,0x1df75b5af707f6fb,0x22df05b095af703a,0x7078bfc12df502fb,0xcf1dfd8f7071b0ad,0x705fd12df200b00b,0x909d707e1df99f70,0x08606060600b00b0,0x6068191dff12df1b,0x90606060a0f86068,0x8606807f022df908,0xdf67f01c7c0d8606,0x9e1df1ca5fc8f122,0x1c2b1df1cf0de1df,0xf17f75fdcf08f1df,0xc0b06c01c29fdf1d,0xf53f222df7cf01c7,0xdfa9fdcf0e3f1cb5,0x1df1c47fae1df7a1,0xb71df95f0202dfff,184991772]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 124 = stop_d_8.length := rfl
def stop_d_9 : List (List Nat) := [[Kh,Ja,Jc,Jd,Je,Jb,Jf],[Ki,Ja,Jc,Jd,Je,Jb,Jf],[Jy,Ja,Jc,Jd,Jb,Jf],[Qr,Ja,Jc,Jd,Je,Jb,Jf],[Jv,Ja,Jc,Jd,Je,Jb,Jf],[Jj,Ja,Jc,Jd,Je,Jb,Jf],[Ji,Ja,Jc,Jd,Je,Jb,Jf],[Ja,Jl,Jc,Jd,Je,Jb,Jf],[Ja,Jc,Jd,Jg,Je,Jb,Jf],[Ja,Jc,Jd,Je,Km,Jb,Jf],[Ja,Jc,Jd,Je,Jm,Jb,Jf],[Ja,Jc,Jd,Je,Jb,Jf,Jn],[Ja,Jc,Jd,Je,Jb,Jf,Jo],[Ja,Jc,Jd,Je,Jb,Jf,Jh],[Ja,Jc,Jd,Jb,Jf,Jh]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 124) (nx := stop_x_8) (decHints stop_P 608 [0xffaf12ff1f07c39f,0xb080800bf0f66f80,0xf22f1b1c7c41f1c0,0xfc1c70741f1c7002,0xd31f25f51ff1f07c,0x0b080800b04b05fd,0x7076d7d91c7c8d1c,0xc7c6c8d1c7093d1c,0x0df813ffd76f00f1,0x8f361df80bf2f0c8,0x08606060604be8fc,0x860686c832f84f1b,0x0c80df86c860686c,0x75f80beafd1f8f2f,0x90f908906060604b,0x0686c860686c894f,0xf1b36f5d36f06c86,0xdba7f20f62fb7f52,0x4fdb81b27f81d72f,0x7fa6f18f6b4af6ca,0xb4f6b80f1b271df1,0x5d36f1b36f5d1b7c,0xafdb36f5ddb5d36f,0xf52f1b6b36f5d6b4,0x71f0db0fa0f20f62,0x6fdb6b23f1b4afdb,0xaf6d82f6b4af94f9,0x46f6bfd81f10fdb4,0xd9a7fc2f40f46f4d,0x29f8b2f33febb7f2,0x8f5b3af6c28feb89,0x5b31f919ff8f58f3,0x94d46f4d46f7c92f,0xfeb46f4deb946f4d,0x0f2d95b46f4d5b3a,0x4feb0db0fa0fc2f4,0x902f48f5b3af32fc,0xaf5bb6f93afeba2f,0xaf5b13fa1fc6feb3,0xb8afec1bec8afec8,0xc8afecac98afec91,0xf1bec8afec3cb7fe,0xd4fac3af2d94af52,0x09fe4f3cb7fac898,0xf60fe6f88f3cf1f9,0xcd2f1b2d952f1bf4,0xcdaf93cb1f1bb7fa,0xfacb7f3cd6f9b7fa,0x0dfb7f3c00f98fc1,0xa7f4e0dff2f78f4e,0x4f60fe6f88f4e0df,0x40fc2f40f20f62ff,0x7f84f73f0bc2f3af,0xf4af62f22fe1faba,0xfaba7f90f45f0b20,0xf0b42f855f0b7d65,0xfed61f01f0bfaba7,0xfab76fd8f1bf0ba7,0x4b8f2f60606060a7,0x6cc4f71f73fd2f08,0xc0f53f86c60680b8,0x06086f84b86c8606,0xdaf084b8f2f60606,0xff6f86ca2f96f45f,0xc860680b86c606e0,0x1f7c1c7c74f84b86,0xf1c70748f23fe1fb,0x063f35f3d1c70741,0x2fd0fe21df31f01f,0x800b0800b095f7ce,0x5fd6f7c1c7c41f1c,0x7ffc1c707b6f82f6,0xaf43f80f01f7a8f0,0x0b037f85f8d1c70c,0x7c87c8d1c800b080,0xc86cc6f10f1bfc1f,0x86c50fb8f8e2f1c6,0x30f061df885f1c6c,0x8f98f7c1c7c81c6c,0x815f95f1ca1f81fd,0x1f8161df37f1c68f,442825]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 15 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[Ja,Jc,Jd,Je,Jb,Jf]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 15) (nx := stop_x_9) (decHints stop_P 39 [0xf2f7cf2f7cf2f61f,0x7cf2f7c6c7cf2f7c,0xf12ffc41f7ce40df,0x7ce40df02f6d6c22,0x0df66fdd6c80f51f,0x6ce40df31f7d7ce4,7769918781]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 16999893153209892867
def wit : Circuit := ⟨[⟨.and, [0,4]⟩,⟨.and, [1,2]⟩,⟨.and, [4,5]⟩,⟨.or, [3,5]⟩,⟨.and, [7,9]⟩,⟨.or, [6,10]⟩,⟨.not, [9]⟩,⟨.or, [8,12]⟩,⟨.or, [1,2]⟩,⟨.and, [11,14]⟩,⟨.not, [14]⟩,⟨.and, [13,16]⟩,⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 56) (p3 := 58) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_133828__k13

theorem PEqualNP.Outside.V_meta_133828__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16999893153209892867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16999893153209892867 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_133828__k13.upper, PEqualNP.Outside.V_meta_133828__k13.lower⟩
