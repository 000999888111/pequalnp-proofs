import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127802__k14_aux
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
def full : Nat := 0xffffffffffffffff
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
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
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
  | 0 => 0x2222222222222222 | 1 => 0xc0c0c0c0c0c0c0c | 2 => 0xf000f000f000f0
  | 3 => 0xff000000ff00 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 0x4444444444444444 | 1 => 0x3030303030303030 | 2 => 0xf000f000f000f00
  | 3 => 0xff000000ff0000 | _ => 0xffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999 | 1 => 0xc3c3c3c3c3c3c3c3 | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff | _ => 0xffff00000000ffff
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
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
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
def SignedPair (w : Sig) (flip : Bool) (p n : Row) : Prop :=
  if flip then bit p w = false ∧ bit n w = true else bit p w = true ∧ bit n w = false

def HasSignedCover (T : Sig) (S : Finset Sig) : Prop :=
  ∃ sign : Sig → Bool, ∀ p n, bit p T = true → bit n T = false →
    ∃ w ∈ S, SignedPair w (sign w) p n

theorem signedGatePair {u d} (hd : allowed u d) (a b : Sig) (flip : Bool) (p n : Row)
    (h : SignedPair (bin d a b) flip p n) :
    SignedPair a (flip ^^ (d == 3)) p n ∨ SignedPair b (flip ^^ (d == 2)) p n := by
  rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    cases flip <;> cases hpa : bit p a <;> cases hpb : bit p b <;>
    cases hna : bit n a <;> cases hnb : bit n b <;>
    simp_all [SignedPair, bit_bin]

theorem signedTight {u T k S} (run : Live u T k S) (tight : S.card = k + 1) :
    HasSignedCover T S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact ⟨fun _ => false, fun p n hp hn => ⟨T, Finset.mem_singleton_self _, hp, hn⟩⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfr, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨sg, covers⟩ := ih tail eq
    let fa := sg (bin d a b) ^^ (d == 3)
    let fb := sg (bin d a b) ^^ (d == 2)
    let s' := fun v : Sig => if v = a then fa else if v = b then fb else sg v
    refine ⟨s', ?_⟩
    intro p n hp hn
    obtain ⟨v, hv, cut⟩ := covers p n hp hn
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rcases signedGatePair hd a b (sg (bin d a b)) p n cut with ca | cb
      · exact ⟨a, Finset.mem_insert_self _ _, by simpa [s', fa] using ca⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          by simpa [s', fb, Ne.symm hab] using cb⟩
    · have nva : v ≠ a := fun e => ha (e ▸ hu)
      have nvb : v ≠ b := fun e => hb (e ▸ hu)
      exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),
        by simpa [s', nva, nvb] using cut⟩

def signedPairBits (w : Nat) (flip : Bool) (pair : Nat × Nat) : Bool :=
  if flip then !(w.testBit pair.1) && w.testBit pair.2
  else w.testBit pair.1 && !(w.testBit pair.2)

def blockedSigns : List Nat → List (Nat × Nat) → Bool
  | [], ps => !ps.isEmpty
  | w :: ws, ps =>
    if ps.isEmpty then false else
    let a := ps.filter fun q => !(signedPairBits w false q)
    let b := ps.filter fun q => !(signedPairBits w true q)
    if ps.all (fun q => !(signedPairBits w false q)) then blockedSigns ws b
    else if ps.all (fun q => !(signedPairBits w true q)) then blockedSigns ws a
    else blockedSigns ws a && blockedSigns ws b

theorem blockedSigns_sound (sign : Sig → Bool) {ws : List Nat} {pairs : List (Nat × Nat)}
    (h : blockedSigns ws pairs = true) :
    ∃ q ∈ pairs, ∀ w ∈ ws, signedPairBits w (sign (W w)) q = false := by
  induction ws generalizing pairs with
  | nil =>
    cases pairs with
    | nil => exact False.elim (Bool.noConfusion h)
    | cons q qs => exact ⟨q, List.mem_cons_self .., fun _ hm => nomatch hm⟩
  | cons w ws ih =>
    have extend (b : Bool) (hp : blockedSigns ws (pairs.filter fun q => !(signedPairBits w b q)) = true)
        (ok : ∀ q ∈ pairs, signedPairBits w b q = false → signedPairBits w (sign (W w)) q = false) :
        ∃ q ∈ pairs, ∀ v ∈ w :: ws, signedPairBits v (sign (W v)) q = false := by
      obtain ⟨q,hq,tail⟩ := ih hp
      obtain ⟨hm,miss⟩ := List.mem_filter.mp hq
      refine ⟨q, hm, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ok _ hm (by simpa using miss)
      · exact tail _ hv
    simp only [blockedSigns] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · split at h
      next ha =>
        apply extend true h
        intro q hq hq'
        cases he : sign (W w)
        · simpa using (List.all_eq_true.mp ha q hq)
        · exact hq'
      next =>
        split at h
        next hb =>
          apply extend false h
          intro q hq hq'
          cases he : sign (W w)
          · exact hq'
          · simpa using (List.all_eq_true.mp hb q hq)
        next =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨ha,hb⟩ := h
          cases he : sign (W w)
          · exact extend false ha (fun _ _ miss => by simpa [he] using miss)
          · exact extend true hb (fun _ _ miss => by simpa [he] using miss)
def signedHint (T k : Nat) (ws : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  Nat.beq ws.length (k + 1) &&
  pairs.all (fun q => decide (q.1 < 64) && decide (q.2 < 64) && T.testBit q.1 && !(T.testBit q.2)) &&
  blockedSigns ws pairs

theorem signedHint_sound {T k : Nat} {ws : List Nat} {pairs : List (Nat × Nat)}
    (nd : (ws.map W).Nodup) (ok : signedHint T k ws pairs = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [signedHint, Bool.and_eq_true] at ok
  have len := Nat.eq_of_beq_eq_true ok.1.1
  intro t ht run
  have sc := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at sc
  have tk : t = k := by omega
  subst t
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, len]
  obtain ⟨sign, cover⟩ := signedTight run tight
  obtain ⟨⟨a, b⟩, member, missing⟩ := blockedSigns_sound sign ok.2
  have valid := List.all_eq_true.mp ok.1.2 (a,b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨a, valid.1.1.1⟩
  let n : Row := ⟨b, valid.1.1.2⟩
  have hp : bit p (W T) = true := (bit_W p T).trans valid.1.2
  have hn : bit n (W T) = false := (bit_W n T).trans valid.2
  obtain ⟨w, hw, cut⟩ := cover p n hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  have miss := missing v hv
  cases eq : sign (W v) <;>
    simp [SignedPair, signedPairBits, eq, bit_W, p, n] at cut miss <;>
    simp [cut.1, cut.2] at miss

abbrev SignedD := Nat × List (Nat × Nat)
abbrev SignedM := SignedD
def mkSignedM (q : SignedD) : SignedM := q
def signedCfgOK (T : Nat) (q : SignedD) := Nat.beq q.1 T
abbrev Tabs := List CutV × List SignedD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List SignedD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if u then
      match get16 kwms (Nat.sub i n0) with
      | some q => signedHint q.1 k (kidRaw rest a b z ka kb) q.2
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


def signedRowOK (T : Nat) (q : Nat × Nat) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2 64 && T.testBit q.1 && !(T.testBit q.2)

def twoPairConflict (T k w : Nat) (ws : List Nat) (q r : Nat × Nat) : Bool :=
  Nat.beq ws.length (k + 1) && signedRowOK T q && signedRowOK T r &&
  signedPairBits w false q && signedPairBits w true r &&
  ws.all (fun v => Nat.beq v w ||
    ((v.testBit q.1 == v.testBit q.2) && (v.testBit r.1 == v.testBit r.2)))

theorem forcedWireSign {T w : Nat} {ws : List Nat} {q : Nat × Nat} {flip : Bool} {sg : Sig → Bool}
    (cover : ∀ p n, bit p (W T) = true → bit n (W T) = false →
      ∃ v ∈ (ws.map W).toFinset, SignedPair v (sg v) p n)
    (valid : signedRowOK T q = true) (dir : signedPairBits w flip q = true)
    (others : ∀ v ∈ ws, v ≠ w → v.testBit q.1 = v.testBit q.2) : sg (W w) = flip := by
  simp only [signedRowOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at valid
  let p : Row := ⟨q.1,valid.1.1.1⟩
  let n : Row := ⟨q.2,valid.1.1.2⟩
  obtain ⟨signal, hs, cut⟩ := cover p n ((bit_W p T).trans valid.1.2) ((bit_W n T).trans valid.2)
  obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  subst signal
  have diff : v.testBit q.1 ≠ v.testBit q.2 := by
    cases h : sg (W v) <;> simp [SignedPair,h,bit_W,p,n] at cut <;> simp [cut.1,cut.2]
  have eq : v = w := by
    by_contra h
    exact diff (others v hv h)
  subst v
  cases h : sg (W w) <;> cases flip <;>
    simp_all [SignedPair,signedPairBits,bit_W,p,n]

theorem twoPairConflict_sound {T k w : Nat} {ws : List Nat} {q r : Nat × Nat}
    (nd : (ws.map W).Nodup) (ok : twoPairConflict T k w ws q r = true) :
    Impossible true (W T) k (ws.map W).toFinset := by
  simp only [twoPairConflict,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨len,hq⟩,hr⟩,dq⟩,dr⟩,hw⟩ := ok
  have others (v : Nat) (hv : v ∈ ws) (ne : v ≠ w) :
      v.testBit q.1 = v.testBit q.2 ∧ v.testBit r.1 = v.testBit r.2 := by
    have h := List.all_eq_true.mp hw v hv
    simpa [Nat.beq_eq,ne,Bool.and_eq_true] using h
  intro t ht run
  have size {u target j S} (h : Live u target j S) : S.card ≤ j + 1 := by
    induction h using Live.ind with
    | stop hp => simp
    | @binary j U a b d hd ha hb hab hf _ ih =>
      have h' : bin d a b ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      rw [Finset.card_insert_of_notMem h'] at ih
      have h1 := Finset.card_insert_le (a := a) (s := insert b U)
      have h2 := Finset.card_insert_le (a := b) (s := U)
      omega
  have tight : (ws.map W).toFinset.card = k + 1 := by
    rw [List.toFinset_card_of_nodup nd, List.length_map, Nat.eq_of_beq_eq_true len]
  have bound := size run
  have teq : t = k := by omega
  subst t
  obtain ⟨sg, cover⟩ := signedTight run tight
  have pos := forcedWireSign cover hq dq (fun v hv ne => (others v hv ne).1)
  have neg := forcedWireSign cover hr dr (fun v hv ne => (others v hv ne).2)
  exact Bool.noConfusion (pos.symm.trans neg)

abbrev WireMasks := Nat × Nat × Nat × Nat
abbrev MaskTable := List WireMasks × List Nat × List Nat
abbrev PairWitness := Nat × (Nat × Nat) × (Nat × Nat)
abbrev SignCache := MaskTable × List PairWitness

def wireMaskAt (xs : List WireMasks) (w : Nat) : WireMasks :=
  (xs.find? fun x => Nat.beq x.1 w).getD (w,0,0,0)

def newWireMasks (xs : List WireMasks) (a b z : Nat) : WireMasks :=
  let x := wireMaskAt xs a
  let y := wireMaskAt xs b
  let op := if Nat.beq z (Nat.land a b) then 0 else if Nat.beq z (Nat.lor a b) then 1
    else if Nat.beq z (Nat.xor a (Nat.land a b)) then 2 else 3
  let pos := nb op x.2.1 y.2.1
  let negs := nb op x.2.2.1 y.2.2.1
  (z,pos,negs,Nat.xor pos negs)

def exclusivePairMask (xs : List WireMasks) : Nat × Nat :=
  xs.foldl (fun acc w => (Nat.lor acc.1 w.2.2.2, Nat.lor acc.2 (Nat.land acc.1 w.2.2.2))) (0,0)

def firstConflict (only : Nat) : List WireMasks → Option (Nat × Nat × Nat)
  | [] => none
  | w :: ws =>
    let own := Nat.land only w.2.2.2
    let yes := Nat.land own w.2.1
    let no := Nat.xor own yes
    if yes != 0 && no != 0 then some (w.1, Nat.log2 yes, Nat.log2 no)
    else firstConflict only ws

def fullPair (c : MaskTable) (a b z : Nat) (ja jb : Bool) : Option (Nat × (Nat × Nat) × (Nat × Nat)) :=
  let ws := newWireMasks c.1 a b z :: c.1.filter (fun w =>
    (!Nat.beq w.1 a || ja) && (!Nat.beq w.1 b || jb))
  let m := exclusivePairMask ws
  match firstConflict (Nat.xor m.1 m.2) ws with
  | none => none
  | some (w,x,y) =>
    let rows := fun e => (Nat.log2 (c.2.1.getD (e / c.2.2.length) 0),
      Nat.log2 (c.2.2.getD (e % c.2.2.length) 0))
    some (w,rows x,rows y)

def rowPair (ps qs : List Nat) (e : Nat) : Nat × Nat :=
  (Nat.log2 (ps.getD (e / qs.length) 0), Nat.log2 (qs.getD (e % qs.length) 0))

def makeSignCache (ws : List WireMasks) (ps qs : List Nat) : SignCache :=
  let m := exclusivePairMask ws
  let unique := Nat.xor m.1 m.2
  let hints := ws.filterMap fun v =>
    let own := Nat.land unique v.2.2.2
    let yes := Nat.land own v.2.1
    let no := Nat.xor own yes
    bif !(Nat.beq yes 0) && !(Nat.beq no 0) then
      some (v.1,rowPair ps qs (Nat.log2 yes),rowPair ps qs (Nat.log2 no))
    else none
  ((ws,ps,qs),hints)

def preservedPair (a b z : Nat) (ka kb : Bool) (w : PairWitness) : Bool :=
  (!Nat.beq w.1 a || ka) && (!Nat.beq w.1 b || kb) &&
  (z.testBit w.2.1.1 == z.testBit w.2.1.2) && (z.testBit w.2.2.1 == z.testBit w.2.2.2)

def automaticPair (c : SignCache) (a b z : Nat) (ka kb : Bool) : Option PairWitness :=
  match c.2.find? (preservedPair a b z ka kb) with
  | some w => some w
  | none => fullPair c.1 a b z ka kb

def autoHint (u : Bool) (k : Nat) (kwms : List (List SignedM)) (c : SignCache)
    (rest : List Nat) (a b z : Nat) (ja jb : Bool) : Bool :=
  if !u || !(Nat.beq k (rest.length + bl ja + bl jb)) then false else
  match get16 kwms 0 with
  | none => false
  | some entry =>
    match automaticPair c a b z ja jb with
    | none => false
    | some h => twoPairConflict entry.1 k h.1 (kidRaw rest a b z ja jb) h.2.1 h.2.2
def chkBr (cache : SignCache) (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else if autoHint u k kwms cache (prefWs ++ bsWs) a b z ka kb then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (cache : SignCache) (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr cache u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr cache u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr cache u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr cache u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (cache : SignCache) (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill cache true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill cache true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill cache true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill cache true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill cache false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill cache false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (cache : SignCache) (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (cache : SignCache) (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK cache u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK (makeSignCache winfo PM QM) u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List SignedM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (signedCfgOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (signedCfgOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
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
      cases hu : u with
      | false => simp [hu] at hi
      | true =>
        simp only [hu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkSignedM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hcfg : signedCfgOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true hcfg
          rw [← kidRaw_fin]
          apply signedHint_sound (kidRaw_nd nk)
          simpa only [mkSignedM, eqT] using hi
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
theorem autoHint_sound {u R T t k c rest a b z ka kb} (ht : TabsP u R T t)
    (nd : (kidW rest a b z ka kb).Nodup)
    (h : autoHint u k (toC16 (t.kws.map mkSignedM)) c rest a b z ka kb = true) :
    Impossible u (W T) k (kidW rest a b z ka kb).toFinset := by
  cases hu : u with
  | false => simp [autoHint, hu] at h
  | true =>
    simp only [autoHint,hu,Bool.not_true,Bool.false_or] at h
    split at h
    · exact False.elim (Bool.noConfusion h)
    · cases he : get16 (toC16 (t.kws.map mkSignedM)) 0 with
      | none => rw [he] at h; exact False.elim (Bool.noConfusion h)
      | some entry =>
        rw [he] at h
        cases hp : automaticPair c a b z ka kb with
        | none => rw [hp] at h; exact False.elim (Bool.noConfusion h)
        | some pairs =>
          rw [hp] at h
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem he)
          have eqT : q.1 = T := Nat.eq_of_beq_eq_true (List.all_eq_true.mp ht.2.1 q hq)
          rw [← kidRaw_fin]
          apply twoPairConflict_sound (w := pairs.1) (q := pairs.2.1) (r := pairs.2.2) (kidRaw_nd nd)
          simpa only [mkSignedM,eqT] using h
theorem chkBr_ok {cache : SignCache} {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr cache u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hauto : autoHint u k (toC16 (t.kws.map mkSignedM)) cache (prefWs ++ bsWs) a b (nb o a b) ja jb with
    | true => exact autoHint_sound ht nk hauto
    | false =>
      simp only [hauto, Bool.false_eq_true, ↓reduceIte] at hbr
      cases hs with
      | nil => cases hbr
      | cons h hs'' =>
        dsimp only at hbr
        cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
        · rw [hi] at hbr; cases hbr
        · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {cache : SignCache} {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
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
    (hchk : chkOpKill cache u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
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
  set kwms := toC16 (t.kws.map mkSignedM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr cache u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr cache u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr cache u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {cache : SignCache} {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill cache u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok (cache := cache) ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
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
        else chkOpKill cache false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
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
        else chkOpKill cache true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill cache true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill cache true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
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
theorem goBK_ok {cache : SignCache} {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
        cases hpk_eq : pairKill cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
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
            have hgo'' : goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {cache : SignCache} {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List SignedM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK cache u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill cache u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill cache u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
        cases hbk0 : goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK cache u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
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
            have hgo' : goAK cache u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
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
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs = some hs_out) :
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
    let cache : SignCache := makeSignCache winfo (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
    have hgo' : goAK cache u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill cache u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next)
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
      (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) t.perms (toC16 next) s hs with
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
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List SignedM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkSignedM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkSignedM)) := by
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


def onMap (m : Nat → Nat) (i : Nat) (f : Nat → Bool) : Bool :=
  (List.range 64).all (fun r => (xN i).testBit (m r % 64) == f r)

def axesOnMap (u : Bool) (m : Nat → Nat) (R' : List Nat) (i : Nat) : Bool :=
  onMap m i (fun _ => false) || onMap m i (fun _ => true) ||
  R'.any (fun j => onMap m i (fun r => (xN j).testBit r) ||
    (u && onMap m i (fun r => !((xN j).testBit r))))

def sliceMapChk (u : Bool) (m : Nat → Nat) (R : List Nat) (T : Nat) (R' : List Nat)
    (G d : Nat) (vs : List Nat) (flip : Bool) : Bool :=
  (!flip || u) && vs.all (fun v => R.contains v) && R.all (axesOnMap u m R') &&
  (List.range 64).all (fun r => d.testBit (m r % 64) && ((T.testBit (m r % 64) ^^ flip) == G.testBit r))

def mappedRow (m : Nat → Nat) (r : Row) : Row := ⟨m r.val % 64, Nat.mod_lt _ (by decide)⟩

theorem onMap_eq {m i g} (h : onMap m i g = true) :
    restrictRows (mappedRow m) (observe (W (xN i))) = fun r => g r.val := by
  funext r
  have e := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  change bit (mappedRow m r) (W (xN i)) = g r.val
  rw [bit_W]
  exact beq_iff_eq.mp e

theorem mapAvail {m i u R'} (h : axesOnMap u m R' i = true) :
    Available u ((rootsW R').map observe) (restrictRows (mappedRow m) (observe (W (xN i)))) := by
  simp only [axesOnMap, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with (h | h) | ⟨j,hj,hjv⟩
  · exact Or.inr (Or.inl ⟨false,onMap_eq h⟩)
  · exact Or.inr (Or.inl ⟨true,onMap_eq h⟩)
  · have hav : Available u ((rootsW R').map observe) (observe (W (xN j))) :=
      Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
    rcases hjv with pos | ⟨hu,neg⟩
    · have e : (fun r : Row => (xN j).testBit r.val) = observe (W (xN j)) := by
        funext r; exact (bit_W r _).symm
      rw [onMap_eq pos,e]; exact hav
    · have e : (fun r : Row => !((xN j).testBit r.val)) = inv (observe (W (xN j))) := by
        funext r; exact congrArg Bool.not (bit_W r _).symm
      rw [onMap_eq neg,e]; exact avail_inv hu hav

theorem mkMapSlice {u R T R' E' G d L vs flip} (m : Nat → Nat)
    (hB' : baseOK G R' E' = true) (hL : LowN u R' G L)
    (h : sliceMapChk u m R T R' G d vs flip = true) : SliceProp u R T (d,L,vs,flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceMapChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hvs⟩, haxes⟩, hr⟩ := h
  let f := mappedRow m
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (m r.val % 64) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact mapAvail (haxes i hi)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,hvs⟩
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

def tieRow (vs : List Nat) (d j : Nat) (inv : Bool) (r : Nat) : Nat :=
  let w := rowOf vs 0 r
  Nat.lor w (if w.testBit j ^^ inv then 2^d else 0)
namespace Packed
abbrev BitStream := Nat × Nat × List Nat
def refill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1+63, ws)
def advance (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n,s.2.1-n,s.2.2)
def readHints (code : Nat → Nat × Nat) : Nat → Nat → BitStream → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | n+1, fresh, input, acc =>
    let s := refill input
    let a := code s.1
    let bits := s.1 >>> a.2
    if a.1 = 8192 then readHints code n fresh (advance s (a.2+13)) ((bits &&& 8191)::acc)
    else if a.1 = 8193 then readHints code n (fresh+1) (advance s a.2) (fresh::acc)
    else if a.1 = 8194 then readHints code n fresh (advance s (a.2+4)) (pushRep (acc.headD 0) ((bits &&& 15)+4) acc)
    else readHints code n fresh (advance s a.2) (a.1::acc)
def hints (code : Nat → Nat × Nat) (ops fresh : Nat) (data : List Nat) : List Nat :=
  readHints code ops fresh (0,0,data) []
def readState (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse,st)
  | n+1, st, acc =>
    let s := refill st
    let word := get16D words (s.1 &&& ((1 <<< width)-1))
    readState words width n (advance s width) (word::acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def readStates (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let used := maskWords roots s.1
    let p := readState words width ((s.1 >>> nw) &&& 15) (advance s (nw+4)) []
    mergeWords used p.1 :: readStates roots words width nw n p.2
def states (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  readStates roots words width roots.length n (0,0,data)
def readWords (palette : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let m := (1 <<< width)-1
    let p := get16D palette (s.1 &&& m)
    let q := get16D palette ((s.1 >>> width) &&& m)
    let t := refill (advance s (2*width))
    let r := get16D palette (t.1 &&& m)
    let v := get16D palette ((t.1 >>> width) &&& m)
    (p + (q <<< 16) + (r <<< 32) + (v <<< 48)) :: readWords palette width n (advance t (2*width))
def words (palette : List (List Nat)) (w n : Nat) (data : List Nat) : List Nat :=
  readWords palette w n (0,0,data)
def readCuts : Nat → BitStream → List (Nat × List (Nat × Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let v := s.1
    let j := v &&& 63
    let len := (v >>> 6) &&& 3
    let a := ((v >>> 8) &&& 3, (v >>> 10) &&& 7, (v >>> 13) &&& 7)
    let b := ((v >>> 16) &&& 3, (v >>> 18) &&& 7, (v >>> 21) &&& 7)
    (j, if len = 0 then [] else if len = 1 then [a] else [a,b]) :: readCuts n (advance s (8 + 8*len))
def readPairs : Nat → BitStream → List (Nat × Nat) × BitStream
  | 0, s => ([],s)
  | n+1, st =>
    let s := refill st
    let tail := readPairs n (advance s 12)
    ((s.1 &&& 63,(s.1 >>> 6) &&& 63)::tail.1,tail.2)
def readCores : Nat → BitStream → List (List (Nat × Nat))
  | 0, _ => []
  | n+1, st =>
    let s := refill st
    let t := readPairs (s.1 &&& 15) (advance s 4)
    t.1 :: readCores n t.2

end Packed
theorem weakenMapLower {u R T h l} (bound : l ≤ h) (proof : LowN u R T h) : LowN u R T l :=
  fun p b hr ha => Nat.le_trans bound (proof p b hr ha)
namespace C0
def tar : Nat := 0x6666666666666666
def roots : List Nat := [0,1]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def tabs : Tabs := (cuts.map (mkCut true sl),[], [[]],[1,2],[0,3])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,4]
def qm : List Nat := [1,8]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 0 3 2 2 4 5 15 pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def d2_0 : List (List Nat) := [[v0,v1]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p2_0 : LevelN true tar 2 d2_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 1) (by decide +kernel) rfl (by decide +kernel)
def d2 := d2_0
theorem p2 : LevelN true tar 2 d2 := p2_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 3 := lowSearch base p2 (by decide +kernel)
end C0
namespace C4
def tar : Nat := 0x7a7a7a7a7a7a7a7a
def roots : List Nat := [0,1,2]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,8,16,32,64]
def qm : List Nat := [1,4,128]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 7 5 3 8 4681 32767 pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def d3_0 : List (List Nat) := [[v0,v1,v2]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 4 := lowSearch base p3 (by decide +kernel)
end C4
namespace C10
def tar : Nat := 0x606060606060606
def roots : List Nat := [0,1,2]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,4]
def qm : List Nat := [1,8,16,32,64,128]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 63 2 6 64 65 4095 pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def d3_0 : List (List Nat) := [[v0,v1,v2]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 4 := lowSearch base p3 (by decide +kernel)
end C10
namespace C14
def tar : Nat := 0x1818181818181818
def roots : List Nat := [0,1,2]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [8,16]
def qm : List Nat := [1,2,4,32,64,128]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 63 2 6 64 65 4095 pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def d4_0 : List (List Nat) := [[v0,v1,v2]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C14
namespace C3
def tar : Nat := 0x7f3c7f3c7f3c7f3c
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0x5555555555555555,4,[1,2,3],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,3] 0 ((rowOf [0,1,2] 0 r) ^^^ 1)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [1,2,3] 1 ((rowOf [0,2,1] 0 r) ^^^ 7)) C4.base C4.low (by decide +kernel)
def sl : List SliceD := [(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[2,3,4,5,8,9,10,11,12,13,14],[0,1,6,7,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [4,8,16,32,256,512,1024,2048,4096,8192,16384]
def qm : List Nat := [1,2,64,128,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 2 3 31 11 5 32 0x4210842108421 0x7fffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xc0c0c0c0c0c0c0c0
def v5 : Nat := 0xfcfcfcfcfcfcfcfc
def v6 : Nat := 0xc0c0c0c0c0c0c0c
def v7 : Nat := 0x3030303030303030
def d3_0 : List (List Nat) := [[v0,v4,v5,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
def d4_0 : List (List Nat) := [[v0,v4,v1,v2,v3],[v0,v1,v2,v5,v3],[v6,v0,v1,v2,v3],[v7,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 1) (nx := toC16 d3) [3,3] cfg p3 (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
def d5_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 4) (nx := toC16 d4) [0,1,0,1,0,1,3,4,5,6] cfg p4 (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 6 := lowSearch base p5 (by decide +kernel)
end C3
namespace C11
def tar : Nat := 0x674067406740674
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0x3333333333333333,4,[0,2,3],false) := mkMapSlice (flip := true) (fun r => rowOf [0,2,3] 0 ((rowOf [1,0,2] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [1,2,3] 1 ((rowOf [1,2,0] 0 r) ^^^ 0)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0x2222222222222222,3,[2,3],false) := mkSlice (w := 1) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,3] 0 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0xf000f000f000f00,3,[0,1],false) := mkSlice (w := 8) base C0.base C0.low (by decide +kernel)
def sl : List SliceD := [(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f00,3,[0,1],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[2,4,5,6,9,10],[0,1,3,7,8,11,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [4,16,32,64,512,1024]
def qm : List Nat := [1,2,8,128,256,2048,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 6 7 1023 6 10 1024 0x4010040100401 0xfffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xa0a0a0a0a0a0a0a
def v5 : Nat := 0xaa00aa00aa00aa00
def v6 : Nat := 0xfcfcfcfcfcfcfcfc
def v7 : Nat := 0x3300330033003300
def d5_0 : List (List Nat) := [[v4,v0,v1,v2,v3],[v5,v0,v1,v2,v3],[v0,v1,v2,v6,v3],[v7,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 4) (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
def d6_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := levelStep_fast (nl := 4) (nx := toC16 d5) [0,1,2,1,3,1,7,1,8,1,4,1,0,9,0,3,0,4,0,10,3,4,3,5] cfg p5 (by decide +kernel) rfl (by decide +kernel)
def d6 := d6_0
theorem p6 : LevelN true tar 6 d6 := p6_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 7 := lowSearch base p6 (by decide +kernel)
end C11
namespace C12
def tar : Nat := 0x30a830a830a830a8
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[3,5,7,12,13],[0,1,2,4,6,8,9,10,11,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [8,32,128,4096,8192]
def qm : List Nat := [1,2,4,16,64,256,512,1024,2048,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 2047 5 11 2048 17600780175361 0x7fffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d4_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C12
namespace C13
def tar : Nat := 0x766076607660766
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,3] 0 ((rowOf [0,2,1] 0 r) ^^^ 7)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) base C10.base C10.low (by decide +kernel)
def sl : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,2,5,6,8,9,10],[0,3,4,7,11,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,4,32,64,256,512,1024]
def qm : List Nat := [1,8,16,128,2048,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 2 3 511 7 9 512 0x40201008040201 0x7fffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d5_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 0) (nx := toC16 []) [0,1] cfg (LevelN_nil true tar 4) (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 6 := lowSearch base p5 (by decide +kernel)
end C13
namespace C16
def tar : Nat := 0x360036003600360
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0x5555555555555555,5,[1,2,3],false) := mkSlice (w := 0) base C14.base C14.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [1,2,3] 1 ((rowOf [1,2,0] 0 r) ^^^ 0)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkSlice (w := 4) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xff00ff00ff00ff,4,[0,1,2],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2] 0 ((rowOf [0,1,2] 0 r) ^^^ 7)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xf000f000f000f0,3,[0,1],false) := mkSlice (w := 4) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0x2222222222222222,3,[2,3],false) := mkSlice (w := 1) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s6 : SliceProp true roots tar (0x3333333333333333,4,[0,2,3],false) := mkMapSlice (flip := true) (fun r => rowOf [0,2,3] 0 ((rowOf [1,0,2] 0 r) ^^^ 4)) C4.base C4.low (by decide +kernel)
def sl : List SliceD := [(0x5555555555555555,5,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xf000f000f000f0,3,[0,1],false),(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[0,2,3],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[5,6,8,9],[0,1,2,3,4,7,10,11,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [32,64,256,512]
def qm : List Nat := [1,2,4,8,16,128,1024,2048,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 7 8 4095 4 12 4096 68736258049 0xffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xeeeeeeeeeeeeeeee
def v5 : Nat := 0x4444444444444444
def v6 : Nat := 0xa0a0a0a0a0a0a0a0
def v7 : Nat := 0xfafafafafafafafa
def v8 : Nat := 0x5050505050505050
def v9 : Nat := 0xffaaffaaffaaffaa
def v10 : Nat := 0xaa00aa00aa00aa
def v11 : Nat := 0x5500550055005500
def v12 : Nat := 0xc0c0c0c0c0c0c0c0
def v13 : Nat := 0xfcfcfcfcfcfcfcfc
def v14 : Nat := 0xc0c0c0c0c0c0c0c
def v15 : Nat := 0x3030303030303030
def v16 : Nat := 0xcc00cc00cc00cc00
def v17 : Nat := 0xffccffccffccffcc
def v18 : Nat := 0xcc00cc00cc00cc
def v19 : Nat := 0x3300330033003300
def v20 : Nat := 0xf000f000f000f000
def v21 : Nat := 0xfff0fff0fff0fff0
def v22 : Nat := 0xf000f000f000f0
def v23 : Nat := 0xf000f000f000f00
def v24 : Nat := 0xe0e0e0e0e0e0e0e0
def v25 : Nat := 0xee00ee00ee00ee
def v26 : Nat := 0xb0b0b0b0b0b0b0b0
def v27 : Nat := 0xff44ff44ff44ff44
def v28 : Nat := 0xffa0ffa0ffa0ffa0
def v29 : Nat := 0xff50ff50ff50ff50
def v30 : Nat := 0x50005000500050
def v31 : Nat := 0xf0a0f0a0f0a0f0a0
def v32 : Nat := 0xf050f050f050f050
def v33 : Nat := 0xffc0ffc0ffc0ffc0
def v34 : Nat := 0x5454545454545454
def v35 : Nat := 0xaeaeaeaeaeaeaeae
def v36 : Nat := 0xff0cff0cff0cff0c
def v37 : Nat := 0xf300f300f300f300
def v38 : Nat := 0xff30ff30ff30ff30
def v39 : Nat := 0x30003000300030
def v40 : Nat := 0xeeaaeeaaeeaaeeaa
def v41 : Nat := 0xfcf0fcf0fcf0fcf0
def v42 : Nat := 0x30f030f030f030f0
def v43 : Nat := 0xf0c0f0c0f0c0f0c0
def v44 : Nat := 0xf030f030f030f030
def v45 : Nat := 0xbbaabbaabbaabbaa
def v46 : Nat := 0xfaaafaaafaaafaaa
def v47 : Nat := 0xfcccfcccfcccfccc
def v48 : Nat := 0xccc0ccc0ccc0ccc
def v49 : Nat := 0x5550555055505550
def v50 : Nat := 0xccc0ccc0ccc0ccc0
def v51 : Nat := 0x3330333033303330
def v52 : Nat := 0xafaaafaaafaaafaa
def v53 : Nat := 0xcfcccfcccfcccfcc
def v54 : Nat := 0xffe0ffe0ffe0ffe0
def v55 : Nat := 0xe000e000e000e0
def v56 : Nat := 0xf010f010f010f010
def v57 : Nat := 0x4f444f444f444f44
def d3_0 : List (List Nat) := [[v55,v23,v0,v1],[v22,v57,v0,v1],[v1,v43,v28],[v1,v32,v38]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g4 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 4) (nx := toC16 d3) hs cfg p3 (by decide +kernel) rfl
def d4_0 : List (List Nat) := [[v0,v1,v2,v3,v54],[v55,v0,v1,v2,v3],[v0,v1,v24,v20,v3],[v23,v0,v1,v24,v3],[v0,v1,v56,v2,v3],[v25,v0,v1,v2,v21],[v25,v23,v0,v1,v2],[v22,v23,v0,v1,v4],[v0,v26,v1,v3,v21],[v22,v0,v26,v1,v3],[v0,v1,v20,v2,v27],[v22,v0,v1,v2,v27],[v22,v23,v5,v0,v1],[v57,v0,v1,v2,v3],[v1,v2,v28,v17],[v6,v1,v43,v3],[v15,v1,v3,v29],[v1,v31,v2,v17]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := g4 [8,8,8,8,9,9,10,10,4,4] (by decide +kernel)
def d4_1 : List (List Nat) := [[v15,v1,v32,v3],[v10,v1,v2,v38],[v22,v0,v1,v53]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_1 : LevelN true tar 4 d4_1 := g4 [11,11] (by decide +kernel)
def d4 := (d4_0 ++ d4_1)
theorem p4 : LevelN true tar 4 d4 := (LevelN_append p4_0 p4_1)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g5 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 21) (nx := toC16 d4) hs cfg p4 (by decide +kernel) rfl
def d5_0 : List (List Nat) := [[v0,v1,v24,v2,v3],[v25,v0,v1,v2,v3],[v0,v1,v4,v20,v2,v3],[v0,v1,v4,v2,v3,v21],[v22,v0,v1,v4,v2,v3],[v23,v0,v1,v4,v2,v3],[v0,v26,v1,v2,v3],[v0,v1,v2,v3,v27],[v5,v0,v1,v20,v2,v3],[v5,v0,v1,v2,v3,v21],[v22,v5,v0,v1,v2,v3],[v23,v5,v0,v1,v2,v3],[v8,v1,v2,v3],[v1,v2,v3,v28],[v6,v12,v1,v2,v3],[v15,v6,v1,v2,v3],[v6,v1,v2,v3,v17],[v18,v6,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := g5 [0,1,8,9,10,11,0,9,12,1,13,14,10,13,9,15,11,14,15,0,1,16,17,1,0,18,19,18,16,17,19,20,21,20,0,0,4,1,2,5,22,4,4,4,4,1,0,0,2,5,22,23,2] (by decide +kernel)
def d5_1 : List (List Nat) := [[v0,v1,v2,v3,v29],[v8,v1,v2,v3,v29],[v1,v2,v3,v29],[v30,v1,v2,v3],[v8,v1,v13,v3],[v15,v8,v1,v2,v3],[v15,v8,v1,v3],[v8,v1,v2,v3,v17],[v0,v1,v31,v2,v3],[v15,v1,v2,v3,v9],[v1,v2,v3,v9,v17],[v1,v2,v9,v17],[v19,v1,v2,v9],[v1,v31,v2,v3,v9],[v1,v31,v2,v3],[v1,v32,v2,v3],[v1,v2,v3,v9],[v10,v12,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_1 : LevelN true tar 5 d5_1 := g5 [1,0,1,1,4,24,4,5,4,4,0,0,1,1,1,4,1,4,4,5,5,4,5,2,4,4,5,2,4,4,2,0,0,2,2,5,5,24,5,4,4,5,4,0,1,1,4,5,3,4,4,5,5,3,3,25,5,0,0,3,5,3,5,4,4,4,4,1,5,4,25,4,1,1,0,0,4,4,4,26,0,0,4,1,4,4,5,3,4,1,0,0] (by decide +kernel)
def d5_2 : List (List Nat) := [[v10,v15,v1,v2,v3],[v10,v1,v2,v3,v17],[v10,v18,v1,v2,v3],[v15,v0,v1,v2,v3],[v0,v1,v2,v3,v33],[v34,v1,v2,v3],[v35,v1,v2,v3],[v0,v1,v2,v36],[v0,v1,v2,v37],[v0,v1,v2,v3,v38],[v39,v0,v1,v2,v3],[v15,v0,v1,v3,v21],[v22,v15,v0,v1,v3],[v1,v40,v2,v3],[v0,v1,v41,v3],[v42,v0,v1,v3],[v0,v1,v20,v2,v17],[v22,v0,v1,v2,v17]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_2 : LevelN true tar 5 d5_2 := g5 [26,27,3,5,3,5,5,6,0,0,4,1,0,0,1,4,6,6,2,2,4,4,6,6,2,2,3,3,6,2,3,6,27,2,5,6,6,5,3,4,6,6,4,1,0,0,2,2,3,3,6,2,3,6,4,4,3,3,6,6,5,6,5,6,4,2] (by decide +kernel)
def d5_3 : List (List Nat) := [[v0,v1,v43,v2,v3],[v0,v1,v44,v2,v3],[v0,v1,v2,v3,v17],[v45,v1,v2,v3],[v1,v2,v46,v3],[v0,v1,v2,v47,v3],[v0,v2,v47,v3],[v48,v0,v2,v3],[v49,v1,v2,v3],[v0,v50,v2,v3],[v51,v0,v1,v2,v3],[v51,v0,v2,v3],[v22,v23,v0,v1],[v52,v1,v2,v3],[v0,v1,v53,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_3 : LevelN true tar 5 d5_3 := g5 [23,3,5,6,5,4,1,0,0,5,3,4,1,0,0,4,4,3,3,3,3,6,6,4,4,3,3,0,0,4,1,2,5,2,2,4,4,6,6,2,2,4,4,2,2,4,2,4,4,2,2,28,2,15,20,0,0,0,0,28] (by decide +kernel)
def d5 := ((d5_0 ++ d5_1) ++ (d5_2 ++ d5_3))
theorem p5 : LevelN true tar 5 d5 := (LevelN_append (LevelN_append p5_0 p5_1) (LevelN_append p5_2 p5_3))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g6 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 69) (nx := toC16 d5) hs cfg p5 (by decide +kernel) rfl
def d6_0 : List (List Nat) := [[v0,v1,v4,v2,v3],[v5,v0,v1,v2,v3],[v6,v1,v2,v3],[v0,v1,v2,v7,v3],[v8,v0,v1,v2,v3],[v8,v1,v2,v3],[v0,v1,v2,v3,v9],[v1,v2,v3,v9],[v10,v1,v2,v3],[v11,v0,v1,v2,v3],[v0,v12,v1,v2,v3],[v0,v1,v2,v13,v3],[v14,v0,v1,v2,v3],[v15,v0,v1,v2,v3],[v0,v16,v1,v2,v3],[v0,v1,v2,v3,v17],[v18,v0,v1,v2,v3],[v19,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := g6 [0,0,0,1,0,1,0,1,1,0,0,0,8,1,2,1,3,1,9,1,10,11,12,13,1,0,0,0,1,2,1,14,1,15,1,3,0,1,0,0,0,1,1,0,16,17,18,19,0,0,0,0,0,0,20,0,0,21,0,0,0,22,2,2,23,4,24,25,4,4,2,4,2,0,0,0,1,0,1,20,1,0,2,5,6,1,1,5,0,0,3,1,4,1,1,0,1,5,1,6,0,0,1,26,1,3,0,1,0,1,0,0,0,1,0,0,0,1,0,1,5,5,1,5,1,5,0,0,0,1,27,28,1,29,4,5,2,30,2,31,32,4,33,5,4,4,2,4,2,0,1,0,1,0,1,0,1,0,0,0,0,0,1,0,1,5,5,6,1,1,5,34,1,1,2,0,0,5,4,4,35,3,36,37,5,3,38,5,1,1,5,3,4,4,3,39,40,1,1,29,4,0,0,0,0,0,0,0,0,0,0,0,0,41,0,0,42,43,4,4,44,3,45,46,3,3,4,4,3,1,0,42,1,5,1,6,1,2,1,4,0,0,0,1,0,1,0,0,5,3,0,1,0,1,22,5,5,43,6,6,6,47,6,48,6,3,6,2,6,6,6,4,2,2,5,2,30,0,2,0,1,0,1,2,49,4,4,6,2,6,2,47,2,4,4,6,6,2,4,3,2,4,2,0,6,1,50,1,6,0,0,6,6,6,2,6,6,4,51,6,6,3,52,2,2,4,4,6,6,6,2,4,6,0,1,1,0,2,2,6,6,3,53,54,3,23,5,5,31,32,35,44,6,2,6,2,4,4,55,56,0,1,6,57,0,6,0,1,4,4,3,3,6,6,6,6,2,58,6,6,4,59,6,3,6,4,6,3,6,6,24,33,5,36,37,45,5,0,1,0,1,4,4,6,3,6,3,3,3,60,61,62,2,54,2,6,6,0,1,1,0,6,6,6,2,6,63,6,64,25,5,5,46,4,6,6,6,6,3,0,3,1,65,1,3,0,0,3,64,3,2,2,4,6,6,4,4,5,3,38,3,3,4,4,6,3,6,3,3,4] (by decide +kernel)
def d6_1 : List (List Nat) := [[v0,v1,v20,v2,v3],[v0,v1,v2,v3,v21],[v22,v0,v1,v2,v3],[v23,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_1 : LevelN true tar 6 d6_1 := g6 [10,16,0,1,3,66,0,3,0,1,4,4,3,3,6,67,3,68,6,3,69,3,60,3,3,4,2,2,2,3,3,2,11,17,2,2,4,4,0,2,0,1,0,1,2,70,2,55,6,2,71,2,6,72,2,73,2,3,2,2,2,2,4,2,4,0,0,1,4,1,29,0,6,4,54,6,3,3,2,2,12,18,4,4,4,4,4,56,61,4,3,2,2,3,74,0,2,1,75,1,2,0,0,6,76,2,6,2,2,2,3,13,19,2,2,3,3,2,2,2,3,74] (by decide +kernel)
def d6 := (d6_0 ++ d6_1)
theorem p6 : LevelN true tar 6 d6 := (LevelN_append p6_0 p6_1)
def d7_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_0 : LevelN true tar 7 d7_0 := levelStep_fast (nl := 22) (nx := toC16 d6) [0,8,0,9,0,10,11,0,12,13,0,14,15,0,16,17,18,19,20,21,22,23,24,25,26,27,28,29] cfg p6 (by decide +kernel) rfl (by decide +kernel)
def d7 := d7_0
theorem p7 : LevelN true tar 7 d7 := p7_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 8 := lowSearch base p7 (by decide +kernel)
end C16
namespace C18
def tar : Nat := 0x33a833a833a833a8
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[3,5,7,8,9,12,13],[0,1,2,4,6,10,11,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [8,32,128,256,512,4096,8192]
def qm : List Nat := [1,2,4,16,64,1024,2048,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d4_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C18
namespace C20
def tar : Nat := 0xfca0fca0fca0fca0
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def tabs : Tabs := (cuts.map (mkCut true sl),[], [[]],[5,7,10,11,12,13,14,15],[0,1,2,3,4,6,8,9])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [32,128,1024,2048,4096,8192,16384,32768]
def qm : List Nat := [1,2,4,8,16,64,256,512]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 0 255 8 8 256 72340172838076673 0xffffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d3_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 4 := lowSearch base p3 (by decide +kernel)
end C20
namespace C22
def tar : Nat := 0x7360736073607360
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,3] 4 ((rowOf [0,2,1] 0 r) ^^^ 7)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xff00ff00ff00ff,4,[0,1,2],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2] 0 ((rowOf [0,1,2] 0 r) ^^^ 7)) C10.base C10.low (by decide +kernel)
def sl : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[5,6,8,9,12,13,14],[0,1,2,3,4,7,10,11,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [32,64,256,512,4096,8192,16384]
def qm : List Nat := [1,2,4,8,16,128,1024,2048,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 2 3 511 7 9 512 0x40201008040201 0x7fffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xeeeeeeeeeeeeeeee
def v5 : Nat := 0x4444444444444444
def v6 : Nat := 0xffccffccffccffcc
def v7 : Nat := 0xe0e0e0e0e0e0e0e0
def d3_0 : List (List Nat) := [[v0,v1,v7,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
def d4_0 : List (List Nat) := [[v0,v1,v4,v2,v3],[v5,v0,v1,v2,v3],[v0,v1,v2,v6]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 1) (nx := toC16 d3) [3] cfg p3 (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
def d5_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 3) (nx := toC16 d4) [3,4,0,0,5,1] cfg p4 (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 6 := lowSearch base p5 (by decide +kernel)
end C22
namespace C25
def tar : Nat := 0x7f7a7f7a7f7a7f7a
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,3,4,5,6,8,9,10,11,12,13,14],[0,2,7,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,8,16,32,64,256,512,1024,2048,4096,8192,16384]
def qm : List Nat := [1,4,128,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 15 12 4 16 18764998447377 0xffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d4_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C25
namespace C27
def tar : Nat := 0x31a831a831a831a8
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,5,[0,1,3],false) := mkSlice (w := 0) base C14.base C14.low (by decide +kernel)
def sl : List SliceD := [(0xf0f0f0f0f0f0f0f,5,[0,1,3],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[3,5,7,8,12,13],[0,1,2,4,6,9,10,11,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [8,32,128,256,4096,8192]
def qm : List Nat := [1,2,4,16,64,512,1024,2048,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 1 2 1023 6 10 1024 0x4010040100401 0xfffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d5_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 0) (nx := toC16 []) [0,0,0,0] cfg (LevelN_nil true tar 4) (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 6 := lowSearch base p5 (by decide +kernel)
end C27
namespace C28
def tar : Nat := 0x6c406c406c406c4
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,5,[1,2,3],false) := mkSlice (w := 1) base C14.base C14.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,4,[0,1,3],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,3] 0 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0xff00ff00ff00ff00,4,[0,1,2],false) := mkSlice (w := 8) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xf000f000f000f00,3,[0,1],false) := mkSlice (w := 8) base C0.base C0.low (by decide +kernel)
def sl : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf000f000f000f00,3,[0,1],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[2,6,7,9,10],[0,1,3,4,5,8,11,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [4,64,128,512,1024]
def qm : List Nat := [1,2,8,16,32,256,2048,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 4 5 2047 5 11 2048 17600780175361 0x7fffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xa0a0a0a0a0a0a0a
def v5 : Nat := 0xfcfcfcfcfcfcfcfc
def v6 : Nat := 0xc0c0c0c0c0c0c0c
def v7 : Nat := 0xcc00cc00cc00cc00
def v8 : Nat := 0x3300330033003300
def v9 : Nat := 0xf300f300f300f300
def d3_0 : List (List Nat) := [[v4,v1,v9]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
def d4_0 : List (List Nat) := [[v4,v6,v1,v3],[v0,v1,v2,v9]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 1) (nx := toC16 d3) [5,5] cfg p3 (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
def d5_0 : List (List Nat) := [[v4,v1,v2,v3],[v0,v1,v2,v5,v3],[v6,v0,v1,v2,v3],[v0,v7,v1,v2,v3],[v8,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 2) (nx := toC16 d4) [0,0,1,5,1,3,2,6,5] cfg p4 (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
def d6_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := levelStep_fast (nl := 5) (nx := toC16 d5) [0,0,0,0,0,0,0,0,5,0,0,0,0,0,1,6,7,1,8,2,2,9,1,2,1,3] cfg p5 (by decide +kernel) rfl (by decide +kernel)
def d6 := d6_0
theorem p6 : LevelN true tar 6 d6 := p6_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 7 := lowSearch base p6 (by decide +kernel)
end C28
namespace C29
def tar : Nat := 0xf060f060f060f06
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,2,8,9,10,11],[0,3,4,5,6,7,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,4,256,512,1024,2048]
def qm : List Nat := [1,8,16,32,64,128,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d4_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C29
namespace C31
def tar : Nat := 0x7a007a007a007a
def roots : List Nat := [0,1,2,3]
def es : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,1,9)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
def sl : List SliceD := []
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := []
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[1,3,4,5,6],[0,2,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [2,8,16,32,64]
def qm : List Nat := [1,4,128,256,512,1024,2048,4096,8192,16384,32768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 0 1 2047 5 11 2048 17600780175361 0x7fffffffffffff pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def d4_0 : List (List Nat) := [[v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 5 := lowSearch base p4 (by decide +kernel)
end C31
namespace C21
def tar : Nat := 0xf0caaa00f0caaa0
def roots : List Nat := [0,1,2,3,4]
def es : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,1,9),(4,2,18)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,3,4] 1 ((rowOf [2,3,0,1] 0 r) ^^^ 13)) C18.base C18.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xcccccccccccccccc,5,[0,2,3,4],false) := mkSlice (w := 2) base C18.base C18.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0x3333333333333333,5,[0,2,3,4],false) := mkSlice (w := 0) base C12.base C12.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xff00ff00ff00ff,5,[0,1,2,4],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,2,4] 0 ((rowOf [2,0,3,1] 0 r) ^^^ 10)) C25.base C25.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) base C20.base C20.low (by decide +kernel)
def sl : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xff00ff00ff00ff,5,[0,1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[5,7,9,11,13,15,18,19,24,25,26,27],[0,1,2,3,4,6,8,10,12,14,16,17,20,21,22,23,28,29,30,31])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [32,128,512,2048,8192,32768,262144,524288,16777216,33554432,67108864,134217728]
def qm : List Nat := [1,2,4,8,16,64,256,1024,4096,16384,65536,131072,1048576,2097152,4194304,8388608,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 5 6 1048575 12 20 1048576 (mkRep 20 12) (2^(12*20)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xffff0000ffff0000
def v5 : Nat := 0xaaaa0000aaaa
def v6 : Nat := 0xfff0fff0fff0fff0
def v7 : Nat := 0xfffff0f0fffff0f0
def v8 : Nat := 0xf0f00000f0f0000
def d3_0 : List (List Nat) := [[v5,v8,v1,v6]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p3_0 : LevelN true tar 3 d3_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 2) (by decide +kernel) rfl (by decide +kernel)
def d3 := d3_0
theorem p3 : LevelN true tar 3 d3 := p3_0
def d4_0 : List (List Nat) := [[v5,v1,v2,v6,v4],[v5,v1,v2,v3,v7],[v5,v8,v1,v2,v3],[v8,v0,v1,v6,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 1) (nx := toC16 d3) [6,6,6] cfg p3 (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
def d5_0 : List (List Nat) := [[v5,v1,v2,v3,v4],[v0,v1,v2,v6,v4],[v0,v1,v2,v3,v4,v7],[v8,v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 4) (nx := toC16 d4) [6,7,8,6,4,9,7,8,9] cfg p4 (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
def d6_0 : List (List Nat) := [[v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := levelStep_fast (nl := 4) (nx := toC16 d5) [0,6,1,2,1,2,2,1,7,3,4,8,4,9] cfg p5 (by decide +kernel) rfl (by decide +kernel)
def d6 := d6_0
theorem p6 : LevelN true tar 6 d6 := p6_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 7 := lowSearch base p6 (by decide +kernel)
end C21
namespace C26
def tar : Nat := 0x7f3c7a307f3c7a30
def roots : List Nat := [0,1,2,3,4]
def es : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0x5555555555555555,6,[1,2,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,3,4] 0 ((rowOf [0,1,2,3] 0 r) ^^^ 13)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xcccccccccccccccc,6,[0,2,3,4],false) := mkSlice (w := 2) base C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0xffff0000ffff0000,6,[0,1,2,3],false) := mkSlice (w := 16) base C3.base C3.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xffff0000ffff,6,[0,1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2,3] 0 ((rowOf [0,2,3,1] 0 r) ^^^ 7)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,3,4] 1 ((rowOf [2,0,3,1] 0 r) ^^^ 13)) C18.base C18.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) base C25.base C25.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s6 : SliceProp true roots tar (0x55005500550055,4,[1,2,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,4] 0 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s7 : SliceProp true roots tar (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [1,2,3] 17 ((rowOf [0,2,1] 0 r) ^^^ 7)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s8 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false) := mkSlice (w := 0) base C20.base C20.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s9 : SliceProp true roots tar (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkMapSlice (flip := false) (fun r => rowOf [0,2,4] 10 ((rowOf [0,2,1] 0 r) ^^^ 7)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s10 : SliceProp true roots tar (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) base C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s11 : SliceProp true roots tar (0x55000000550000,3,[1,2],false) := mkSlice (w := 16) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s12 : SliceProp true roots tar (0xcc000000cc00,3,[0,2],false) := mkSlice (w := 10) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s13 : SliceProp true roots tar (0xaa00aa00aa00aa,4,[1,2,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,4] 1 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
def sl : List SliceD := [(0x5555555555555555,6,[1,2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0x55005500550055,4,[1,2,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xff000000ff00,4,[0,1,2],false),(0x55000000550000,3,[1,2],false),(0xcc000000cc00,3,[0,2],false),(0xaa00aa00aa00aa,4,[1,2,4],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := (Packed.readCuts 37 (0,0,[0x4206050403020100,0x21014840a820e0c,0x3108310c24210419,0x72187210520850,0x2074028432842044,0x25a8016801816568,0x43a08b904b900b50,0x2883c00684a019]))
def pairs := (Packed.readCores 2 (0,0,[0x464123ce2091844,0x2479c7964123080,1]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[4,5,9,11,12,13,14,18,19,20,21,24,25,26,27,28,29,30],[0,1,2,3,6,7,8,10,15,16,17,22,23,31])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [16,32,512,2048,4096,8192,16384,262144,524288,1048576,2097152,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def qm : List Nat := [1,2,4,8,64,128,256,1024,32768,65536,131072,4194304,8388608,2147483648]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 37 39 16383 18 14 16384 (mkRep 14 18) (2^(18*14)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xffff0000ffff0000
def v5 : Nat := 0x4444444444444444
def v6 : Nat := 0xfafafafafafafafa
def v7 : Nat := 0x5050505050505050
def v8 : Nat := 0xaa00aa00aa00aa00
def v9 : Nat := 0xffaaffaaffaaffaa
def v10 : Nat := 0x5500550055005500
def v11 : Nat := 0xc0c0c0c0c0c0c0c0
def v12 : Nat := 0xc0c0c0c0c0c0c0c
def v13 : Nat := 0xcc00cc00cc00cc00
def v14 : Nat := 0xcc00cc00cc00cc
def v15 : Nat := 0xf000f000f000f000
def v16 : Nat := 0xfff0fff0fff0fff0
def v17 : Nat := 0xf000f000f000f0
def v18 : Nat := 0xf000f000f000f00
def v19 : Nat := 0xfffff0f0fffff0f0
def v20 : Nat := 0xf0f00000f0f0000
def v21 : Nat := 0xf4f4f4f4f4f4f4f4
def v22 : Nat := 0xb0b0b0b0b0b0b0b0
def v23 : Nat := 0xc8c8c8c8c8c8c8c8
def v24 : Nat := 0x8c8c8c8c8c8c8c8c
def v25 : Nat := 0x88cc88cc88cc88cc
def v26 : Nat := 0xf5f0f5f0f5f0f5f0
def v27 : Nat := 0xa0f0a0f0a0f0a0f0
def v28 : Nat := 0xddccddccddccddcc
def v29 : Nat := 0xeaeaeaeaeaeaeaea
def v30 : Nat := 0xffffc0c0ffffc0c0
def v31 : Nat := 0x3f3f00003f3f0000
def v32 : Nat := 0xaeaeaeaeaeaeaeae
def v33 : Nat := 0xaaeeaaeeaaeeaaee
def v34 : Nat := 0xf0fcf0fcf0fcf0fc
def v35 : Nat := 0xf030f030f030f030
def v36 : Nat := 0xccc0ccc0ccc0ccc
def v37 : Nat := 0x5550555055505550
def v38 : Nat := 0xaafaaafaaafaaafa
def v39 : Nat := 0xc0ccc0ccc0ccc0cc
def v40 : Nat := 0xaf0faa00af0faa00
def v41 : Nat := 0x80c080c080c080c0
def v42 : Nat := 0xf8fcf8fcf8fcf8fc
def v43 : Nat := 0x80c080c080c080c
def v44 : Nat := 0x7030703070307030
def v45 : Nat := 0x4c0c4c0c4c0c4c0c
def v46 : Nat := 0xd5c0d5c0d5c0d5c0
def v47 : Nat := 0x5d0c5d0c5d0c5d0c
def v48 : Nat := 0xaaf0aaf0aaf0aaf0
def v49 : Nat := 0xff00ff00ff00ff0
def v50 : Nat := 0xff0ff000ff0ff000
def d4_0 : List (List Nat) := [[v25,v26,v42,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g5 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 1) (nx := toC16 d4) hs cfg p4 (by decide +kernel) rfl
def d5_0 : List (List Nat) := [[v40,v1,v2,v3],[v12,v25,v0,v2,v3,v4],[v41,v25,v0,v2,v3,v4],[v25,v0,v2,v42,v3,v4],[v43,v25,v0,v2,v3,v4],[v44,v25,v0,v2,v3,v4],[v25,v0,v2,v16,v4],[v20,v25,v0,v2,v3],[v45,v0,v1,v2,v3,v4],[v0,v1,v46,v2,v3,v4],[v47,v0,v1,v2,v3,v4],[v25,v1,v2,v26,v3,v4],[v10,v41,v1,v2,v3,v4],[v10,v44,v1,v2,v3,v4],[v12,v10,v25,v2,v3,v4],[v25,v2,v26,v3,v4],[v10,v41,v25,v2,v3,v4],[v10,v25,v2,v42,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := g5 [36,39,6,8,39] (by decide +kernel)
def d5_1 : List (List Nat) := [[v43,v10,v25,v2,v3,v4],[v10,v44,v25,v2,v3,v4],[v10,v25,v2,v16,v4],[v20,v10,v25,v2,v3],[v45,v10,v1,v2,v3,v4],[v10,v1,v46,v2,v3,v4],[v10,v47,v1,v2,v3,v4],[v10,v48,v1,v2,v4],[v10,v1,v2,v16,v19],[v18,v20,v10,v1,v2],[v49,v0,v1,v2,v4],[v0,v1,v2,v3,v50],[v20,v0,v39,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_1 : LevelN true tar 5 d5_1 := g5 [36,14] (by decide +kernel)
def d5 := (d5_0 ++ d5_1)
theorem p5 : LevelN true tar 5 d5 := (LevelN_append p5_0 p5_1)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g6 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 31) (nx := toC16 d5) hs cfg p5 (by decide +kernel) rfl
def d6_0 : List (List Nat) := [[v0,v1,v2,v21,v3,v4],[v0,v22,v1,v2,v3,v4],[v20,v5,v0,v1,v2,v3],[v0,v11,v1,v2,v6,v3,v4],[v12,v0,v1,v2,v6,v3,v4],[v0,v23,v1,v2,v3,v4],[v20,v0,v1,v2,v6,v3],[v24,v0,v1,v2,v3,v4],[v12,v7,v0,v1,v2,v3,v4],[v20,v7,v0,v1,v2,v3],[v10,v1,v2,v3,v4],[v8,v11,v1,v2,v3,v4],[v12,v8,v1,v2,v3,v4],[v8,v1,v2,v3,v19],[v20,v8,v1,v2,v3],[v25,v0,v1,v2,v3,v4],[v25,v0,v2,v3,v4],[v0,v1,v2,v26,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := g6 [1,5,6,2,3,37,29,18,4,0,0,5,6,19,20,21,21,21,21,21,16,15,5,6,24,24,24,24,29,19,29,29,16,16,31,15,16,16,15,31,39,31,31,15,29,31,20,18,11,11,28,38,40,4,28,41,42,43,44,4,28,28,4,33,28,45,6,8,46,4,8] (by decide +kernel)
def d6_1 : List (List Nat) := [[v27,v0,v1,v2,v3,v4],[v10,v0,v11,v1,v2,v3,v4],[v12,v10,v0,v1,v2,v3,v4],[v10,v0,v1,v2,v16,v4],[v20,v10,v0,v1,v2,v3],[v10,v28,v2,v3,v4],[v10,v25,v1,v2,v3,v4],[v10,v25,v2,v3,v4],[v10,v1,v2,v26,v3,v4],[v10,v27,v1,v2,v3,v4],[v10,v11,v1,v2,v3,v4],[v12,v10,v1,v2,v3,v4],[v10,v1,v2,v16,v4],[v18,v10,v1,v2,v4],[v10,v1,v2,v3,v19],[v20,v10,v1,v2,v3],[v0,v11,v1,v29,v2,v3,v4],[v12,v0,v11,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_1 : LevelN true tar 6 d6_1 := g6 [4,11,47,0,2,3,4,8,48,11,38,21,49,40,24,45,0,32,46,31,4,18,34,34,18,18,14,6,8,27,18,50,51,52,38,53,18,18,54,4,28,28,33,33,55,56,57,58,59,6,8,60,50,54,6,8,5,0,4,51,61,5,0,19,20,6,8,62,51,38,21,5,6,19,20,63,53,24,14,59,64,5,6,5,65,17,0,0,6,6,5,5,6,6,6,6,26,66,8,8,8,8,29,29,19,19,65,26,20,20,20,20,20,19,27,60,31,31,17,66,0] (by decide +kernel)
def d6_2 : List (List Nat) := [[v0,v11,v1,v2,v3,v30],[v31,v0,v11,v1,v2,v3],[v14,v0,v11,v2,v3,v4],[v0,v11,v1,v2,v3,v19],[v20,v0,v11,v1,v2,v3],[v12,v0,v32,v1,v2,v3,v4],[v12,v0,v1,v2,v3,v19],[v12,v20,v0,v1,v2,v3],[v33,v1,v2,v3,v4],[v0,v1,v2,v34,v3,v4],[v0,v1,v35,v2,v3,v4],[v14,v18,v0,v1,v2,v4],[v14,v0,v1,v2,v3,v19],[v36,v0,v1,v2,v3,v4],[v0,v1,v15,v2,v16,v4],[v20,v0,v1,v15,v2,v3],[v37,v1,v2,v3,v4],[v0,v1,v2,v3,v16,v19]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_2 : LevelN true tar 6 d6_2 := g6 [32,30,6,32,30,30,4,28,0,0,5,35,8,17,6,17,1,2,3,17,35,1,8,29,67,68,0,0,8,17,65,29,8] (by decide +kernel)
def d6_3 : List (List Nat) := [[v38,v1,v2,v3,v4],[v17,v18,v0,v1,v2,v4],[v17,v0,v1,v2,v3,v19],[v0,v39,v1,v2,v3,v4],[v0,v39,v2,v3,v4],[v18,v20,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_3 : LevelN true tar 6 d6_3 := g6 [0,0,5,35,8,17,67,35,8,29,68,6,6,26,69,32,69,66] (by decide +kernel)
def d6 := ((d6_0 ++ d6_1) ++ (d6_2 ++ d6_3))
theorem p6 : LevelN true tar 6 d6 := (LevelN_append (LevelN_append p6_0 p6_1) (LevelN_append p6_2 p6_3))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g7 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 60) (nx := toC16 d6) hs cfg p6 (by decide +kernel) rfl
def d7_0 : List (List Nat) := [[v5,v0,v1,v2,v3,v4],[v0,v1,v2,v6,v3,v4],[v7,v0,v1,v2,v3,v4],[v8,v1,v2,v3,v4],[v0,v1,v2,v3,v9,v4],[v10,v0,v1,v2,v3,v4],[v10,v1,v2,v3,v4],[v0,v11,v1,v2,v3,v4],[v12,v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_0 : LevelN true tar 7 d7_0 := g7 [1,0,0,0,4,39,4,40,4,5,4,6,3,2,2,3,0,1,0,0,4,0,0,4,7,0,1,1,8,41,0,4,0,0,0,4,0,4,0,4,42,9,43,9,44,1,4,1,0,0,8,45,6,4,5,4,3,2,2,3,4,0,4,1,1,46,0,0,4,5,4,6,3,4,2,2,2,4,3,3,0,4,0,0,0,4,10,0,11,12,47,12,8,48,0,0,0,0,0,0,0,0,0,0,49,0,0,0,0,0,0,50,13,51,13,14,13,5,13,15,13,16,13,6,5,5,6,15,16,52,16,15,53,15,16,16,15,0,0,0,4,0,4,49,14,1,4,1,5,6,6,4,4,6,8,17,0,0,3,2,2,3,4,0,4,4,1,1,1,4,54,55,4,56,4,57,0,0,3,2,2,3,0,18,0,4,0,4,0,4,0,0,0,4,0,0,0,19,0,20,58,59,60,6,8,61,4,18,62,18,63,64,4,65,4,66,0,0,0,20,19,19,20,67,18,68,18,14,18,5,18,20,18,19,18,6,5,69,5,6,70,20,19,71,19,20,72,20,19,19,20,21,0,73,4,21,0,11,4,21,1,21,42,21,11,21,50,58,67,22,21,74,1,1,1,6,5,5,6,3,75,2,2,2,76,3,3,1,1,74,1,1,77,23,1,78,79,0,80,4,4,24,0,74,1,1,1,6,5,5,6,3,2,2,3,24,1,24,43,24,47,24,51,59,68,25,24,74,1,1,1,81,82] (by decide +kernel)
def d7_1 : List (List Nat) := [[v0,v13,v1,v2,v3,v4],[v14,v0,v1,v2,v3,v4],[v0,v1,v15,v2,v3,v4],[v0,v1,v2,v3,v16,v4],[v17,v0,v1,v2,v3,v4],[v18,v0,v1,v2,v3,v4],[v0,v1,v2,v3,v19],[v20,v0,v1,v2,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_1 : LevelN true tar 7 d7_1 := g7 [0,4,0,4,14,14,5,1,6,14,6,14,1,1,3,2,2,3,1,1,5,1,14,6,26,27,0,5,4,83,4,5,0,0,5,1,5,84,5,85,1,1,3,2,2,3,28,28,5,5,77,1,5,1,1,1,5,86,87,17,0,4,0,4,6,6,6,1,88,1,5,5,6,6,3,6,2,2,2,6,3,3,89,5,5,6,26,90,5,5,60,5,69,0,5,0,4,0,4,5,91,14,5,14,1,5,1,89,5,5,5,6,5,92,17,5,5,3,2,2,3,0,5,4,93,4,5,0,0,5,1,1,14,5,6,5,5,3,5,2,2,2,5,3,3,5,5,5,5,94,5,95,17,0,4,4,0,6,6,1,1,1,6,96,97,5,5,6,6,3,2,2,3,6,6,6,6,70,6,86,6,5,94,5,26,98,29,30,29,8,29,8,29,8,29,52,8,29,8,71,29,2,29,2,78,30,81,30,26,30,87,30,2,2,30,2,30,2,26,92,95,26,3,3,3,2,2,2,2,31,3,3,3,31,3,3,32,32,3,3,3,2,3,3,3,3,31,32,31,41,31,45,31,48,31,53,17,31,61,72,79,32,82,32,27,32,17,32,90,17,17,98] (by decide +kernel)
def d7 := (d7_0 ++ d7_1)
theorem p7 : LevelN true tar 7 d7 := (LevelN_append p7_0 p7_1)
def d8_0 : List (List Nat) := [[v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_0 : LevelN true tar 8 d8_0 := levelStep_fast (nl := 17) (nx := toC16 d7) [0,1,0,39,0,40,0,41,0,42,43,0,44,45,0,2,0,3,46,1,47,1,48,1,49,1,3,1,2,1,50,51,52,53,3,2,54,2,3,55,3,2,2,3] cfg p7 (by decide +kernel) rfl (by decide +kernel)
def d8 := d8_0
theorem p8 : LevelN true tar 8 d8 := p8_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 9 := lowSearch base p8 (by decide +kernel)
end C26
namespace C30
def tar : Nat := 0xf06ccc40f06ccc4
def roots : List Nat := [0,1,2,3,4]
def es : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,1,17)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false) := mkSlice (w := 1) base C27.base C27.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,3,4] 0 ((rowOf [0,1,2,3] 0 r) ^^^ 13)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0xff00ff00ff00ff,7,[0,1,2,4],false) := mkSlice (w := 0) base C28.base C28.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xffff0000ffff0000,5,[0,1,2,3],false) := mkSlice (w := 16) base C29.base C29.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xf0f00000f0f0000,4,[0,1,3],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,3] 16 ((rowOf [0,1,2] 0 r) ^^^ 1)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0xf000f000f000f,4,[0,1,4],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,4] 0 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s6 : SliceProp true roots tar (0xf0000000f0000,3,[0,1],false) := mkSlice (w := 16) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s7 : SliceProp true roots tar (0xff000000ff0000,4,[0,1,2],false) := mkSlice (w := 16) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s8 : SliceProp true roots tar (0xaa00aa00aa00aa,5,[1,2,4],false) := mkSlice (w := 1) base C14.base C14.low (by decide +kernel)
def sl : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0xf000f000f000f,4,[0,1,4],false),(0xf0000000f0000,3,[0,1],false),(0xff000000ff0000,4,[0,1,2],false),(0xaa00aa00aa00aa,5,[1,2,4],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := ((Packed.readCuts 40 (0,0,[0x4206420742020100,0xe820a8408820608,0x821082d08102508,0x106a10721062107a,0x228422b422a42294,0x25a845c845e84588,0x1814a500b904b50,0x262127a1272126a1,0xb40102d82132a82,42129411936002])) ++ (Packed.readCuts 18 (0,0,[0xd82134f82134c82,0x49c1704981704a4,0x44ae09ccae08c532,0x5412916c119a6413,0x20b4108094107732,0x5617045480e2550])))
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[2,6,7,10,11,14,15,17,18,24,25,26,27],[0,1,3,4,5,8,9,12,13,16,19,20,21,22,23,28,29,30,31])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [4,64,128,1024,2048,16384,32768,131072,262144,16777216,33554432,67108864,134217728]
def qm : List Nat := [1,2,8,16,32,256,512,4096,8192,65536,524288,1048576,2097152,4194304,8388608,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 58 59 524287 13 19 524288 (mkRep 19 13) (2^(13*19)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xffff0000ffff0000
def v5 : Nat := 0x8888888888888888
def v6 : Nat := 0x2222222222222222
def v7 : Nat := 0xfafafafafafafafa
def v8 : Nat := 0xa0a0a0a0a0a0a0a
def v9 : Nat := 0xaaaa0000aaaa0000
def v10 : Nat := 0xaaaa0000aaaa
def v11 : Nat := 0xfcfcfcfcfcfcfcfc
def v12 : Nat := 0xc0c0c0c0c0c0c0c
def v13 : Nat := 0xcccc0000cccc0000
def v14 : Nat := 0xffffccccffffcccc
def v15 : Nat := 0xcccc0000cccc
def v16 : Nat := 0x3333000033330000
def v17 : Nat := 0xfff0fff0fff0fff0
def v18 : Nat := 0xfffff0f0fffff0f0
def v19 : Nat := 0xf0f00000f0f0000
def v20 : Nat := 0xf8f8f8f8f8f8f8f8
def v21 : Nat := 0x808080808080808
def v22 : Nat := 0x8888000088880000
def v23 : Nat := 0x7777000077770000
def v24 : Nat := 0xf2f2f2f2f2f2f2f2
def v25 : Nat := 0x202020202020202
def v26 : Nat := 0xff22ff22ff22ff22
def v27 : Nat := 0x2222000022220000
def v28 : Nat := 0xdddd0000dddd0000
def v29 : Nat := 0xcececececececece
def v30 : Nat := 0xc4c4c4c4c4c4c4c4
def v31 : Nat := 0xa0a00000a0a0000
def v32 : Nat := 0xf5f50000f5f50000
def v33 : Nat := 0xeeeecccceeeecccc
def v34 : Nat := 0x4444cccc4444cccc
def v35 : Nat := 0xfafaf0f0fafaf0f0
def v36 : Nat := 0xcccceeeecccceeee
def v37 : Nat := 0xcccc4444cccc4444
def v38 : Nat := 0xa8a8a8a8a8a8a8a8
def v39 : Nat := 0xfcfc0000fcfc0000
def v40 : Nat := 0x303000003030000
def v41 : Nat := 0xa2a2a2a2a2a2a2a2
def v42 : Nat := 0xc0c00000c0c0000
def v43 : Nat := 0xffff0c0cffff0c0c
def v44 : Nat := 0xf3f30000f3f30000
def v45 : Nat := 0x2222aaaa2222aaaa
def v46 : Nat := 0xfcfcf0f0fcfcf0f0
def v47 : Nat := 0xaaaa8888aaaa8888
def v48 : Nat := 0xf0f0c0c0f0f0c0c
def v49 : Nat := 0xff00cc00ff00cc
def v50 : Nat := 0xaaaa2222aaaa2222
def v51 : Nat := 0x8888aaaa8888aaaa
def v52 : Nat := 0xf3f3f0f0f3f3f0f0
def v53 : Nat := 0xfffafffafffafffa
def v54 : Nat := 0xa000a000a000a
def v55 : Nat := 0xfffcfffcfffcfffc
def v56 : Nat := 0xc000c000c000c
def v57 : Nat := 0xaaaaa0a0aaaaa0a0
def v58 : Nat := 0xccccc0c0ccccc0c0
def v59 : Nat := 0x3333303033333030
def v60 : Nat := 0xf7f70000f7f70000
def v61 : Nat := 0xfff2fff2fff2fff2
def v62 : Nat := 0xff02ff02ff02ff02
def v63 : Nat := 0x88008800880088
def v64 : Nat := 0xf020f020f020f02
def v65 : Nat := 0xff22ff00ff22ff00
def v66 : Nat := 0xffc4ffc4ffc4ffc4
def v67 : Nat := 0xfdfd0000fdfd0000
def v68 : Nat := 0xffa2ffa2ffa2ffa2
def v69 : Nat := 0x3333cccc3333cccc
def v70 : Nat := 0xfff30000fff30000
def d4_0 : List (List Nat) := [[v19,v0,v1,v61,v4],[v8,v19,v1,v26,v4],[v8,v19,v1,v28,v3],[v19,v0,v1,v28,v17],[v21,v19,v1,v32,v3],[v8,v19,v1,v62,v4],[v8,v19,v1,v67,v3],[v19,v0,v1,v68,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) [] cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g5 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 8) (nx := toC16 d4) hs cfg p4 (by decide +kernel) rfl
def d5_0 : List (List Nat) := [[v5,v1,v2,v26,v4],[v8,v1,v20,v3,v4],[v0,v1,v2,v60,v3],[v21,v19,v0,v1,v3,v4],[v5,v33,v2,v3,v4],[v19,v5,v0,v1,v17,v4],[v8,v1,v24,v3,v4],[v19,v0,v1,v24,v3,v4],[v0,v1,v2,v61,v4],[v0,v1,v2,v62,v4],[v8,v1,v2,v26,v4],[v63,v1,v2,v26,v4],[v64,v0,v1,v2,v4],[v0,v1,v2,v26,v4,v18],[v19,v0,v1,v2,v26,v4],[v0,v1,v2,v65,v4],[v8,v1,v28,v2,v3,v4],[v0,v1,v28,v2,v17,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := g5 [59,38,59,38,60,60,59,61,62] (by decide +kernel)
def d5_1 : List (List Nat) := [[v0,v1,v28,v2,v3,v18],[v19,v0,v1,v28,v2,v3],[v8,v19,v6,v1,v3,v4],[v19,v6,v0,v1,v17,v4],[v0,v1,v2,v66,v4],[v8,v1,v35,v3,v4],[v8,v19,v0,v13,v1,v3],[v8,v1,v2,v60,v3],[v21,v1,v2,v32,v3,v4],[v21,v8,v19,v1,v3,v4],[v8,v1,v2,v62,v4],[v8,v1,v2,v67,v3,v4],[v25,v8,v19,v1,v3,v4],[v8,v1,v2,v66,v4],[v8,v16,v1,v2,v32,v3],[v8,v19,v1,v32,v3],[v8,v19,v13,v1,v3],[v0,v1,v2,v68,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_1 : LevelN true tar 5 d5_1 := g5 [61,62,60,61,59,62,63,63,38,64,65,64,65,56,63,38,66] (by decide +kernel)
def d5_2 : List (List Nat) := [[v19,v41,v0,v1,v3,v4],[v69,v0,v1,v2,v3],[v48,v0,v13,v1,v3],[v19,v0,v13,v1,v17],[v56,v1,v2,v53,v4],[v54,v1,v2,v55,v4],[v0,v1,v2,v17,v70]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_2 : LevelN true tar 5 d5_2 := g5 [66,57,57] (by decide +kernel)
def d5 := ((d5_0 ++ d5_1) ++ d5_2)
theorem p5 : LevelN true tar 5 d5 := (LevelN_append (LevelN_append p5_0 p5_1) p5_2)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g6 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 43) (nx := toC16 d5) hs cfg p5 (by decide +kernel) rfl
def d6_0 : List (List Nat) := [[v6,v5,v1,v2,v3,v4],[v0,v1,v2,v20,v3,v4],[v21,v0,v1,v2,v3,v4],[v22,v0,v1,v2,v3,v4],[v23,v0,v1,v2,v3,v4],[v8,v5,v1,v2,v3,v4],[v5,v9,v1,v2,v3,v4],[v5,v0,v1,v2,v17,v4],[v5,v0,v1,v2,v3,v4,v18],[v19,v5,v0,v1,v2,v3,v4],[v0,v1,v2,v24,v3,v4],[v25,v0,v1,v2,v3,v4],[v6,v0,v1,v2,v26,v4],[v0,v1,v2,v26,v4],[v27,v0,v1,v2,v3,v4],[v0,v1,v28,v2,v3,v4],[v8,v6,v1,v2,v3,v4],[v6,v0,v1,v2,v17,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := g6 [2,59,60,10,6,61,7,62,35,60,36,63,7,64,62,64,65,10,9,66,67,2,68,2,59,2,59,37,37,69,3,70,67,71,38,72,38,73,74,2,75,76,77,78,39,65,69,12,75,9,79,67,29,76,9,80] (by decide +kernel)
def d6_1 : List (List Nat) := [[v6,v0,v1,v2,v3,v4,v18],[v19,v6,v0,v1,v2,v3,v4],[v13,v1,v2,v7,v3,v4],[v16,v1,v2,v7,v3,v4],[v0,v1,v29,v2,v3,v4],[v0,v30,v1,v2,v3,v4],[v31,v0,v1,v2,v3,v4],[v0,v1,v2,v32,v3,v4],[v8,v9,v1,v2,v3,v4],[v8,v0,v13,v1,v2,v3,v4],[v8,v16,v0,v1,v2,v3,v4],[v8,v19,v0,v1,v3,v4],[v21,v8,v1,v2,v3,v4],[v8,v1,v29,v2,v3,v4],[v25,v8,v1,v2,v3,v4],[v8,v30,v1,v2,v3,v4],[v31,v8,v1,v2,v3,v4],[v8,v1,v2,v32,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_1 : LevelN true tar 6 d6_1 := g6 [72,77,66,73,78,79,80,35,39,81,2,40,41,82,83,27,42,62,0,79,83,60,11,84,85,7,86,65,87,12,88,9,89,90,12,82,85,91,43,0,92] (by decide +kernel)
def d6_2 : List (List Nat) := [[v8,v13,v1,v2,v3,v4],[v8,v16,v1,v2,v3,v4],[v8,v19,v1,v3,v4],[v0,v1,v33,v2,v3,v4],[v34,v0,v1,v2,v3,v4],[v0,v1,v2,v35,v3,v4],[v9,v0,v1,v2,v17,v4],[v0,v1,v36,v2,v3,v4],[v0,v37,v1,v2,v3,v4],[v38,v0,v1,v2,v3,v4],[v12,v0,v1,v11,v3,v4],[v0,v1,v2,v39,v3,v4],[v40,v0,v1,v2,v3,v4],[v41,v0,v1,v2,v3,v4],[v42,v0,v1,v2,v3,v4],[v12,v0,v1,v2,v3,v43],[v0,v1,v2,v3,v43],[v12,v0,v1,v2,v44,v3]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_2 : LevelN true tar 6 d6_2 := g6 [93,91,27,0,0,86,89,44,44,11,92,1,43,93,11,63,36,82,10,2,45,94,2,9,95,46,46,26,26,47,47,6,6,26,47,26,6,47,6,47] (by decide +kernel)
def d6_3 : List (List Nat) := [[v0,v1,v2,v44,v3,v4],[v0,v1,v2,v44,v3],[v12,v19,v0,v1,v3,v4],[v45,v0,v1,v2,v3,v4],[v0,v1,v2,v46,v3,v4],[v16,v0,v13,v1,v2,v3],[v0,v13,v1,v2,v3,v14],[v0,v13,v1,v2,v17,v4],[v0,v13,v1,v2,v3,v18],[v19,v0,v13,v1,v2,v3],[v47,v0,v1,v2,v3,v4],[v47,v1,v2,v3,v4],[v48,v0,v1,v3,v4],[v49,v0,v1,v2,v4],[v50,v0,v1,v2,v3,v4],[v15,v16,v0,v1,v2,v3],[v51,v0,v1,v2,v3,v4],[v0,v1,v2,v52,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_3 : LevelN true tar 6 d6_3 := g6 [48,11,27,27,46,46,11,27,27,46,49,62,95,11,2,96,97,98,27,50,83,93,98,11,11,36,36,11,36,11,11,49,11,6,26,49,49,97,6,51,51,51,11,11,11,96,46] (by decide +kernel)
def d6_4 : List (List Nat) := [[v16,v0,v1,v2,v17,v4],[v1,v2,v17,v53,v4],[v54,v0,v1,v2,v17,v4],[v54,v1,v2,v17,v4],[v0,v1,v2,v17,v55,v4],[v56,v0,v1,v2,v17,v4],[v19,v0,v1,v17,v4],[v57,v0,v1,v2,v3,v4],[v0,v58,v1,v2,v3,v4],[v59,v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_4 : LevelN true tar 6 d6_4 := g6 [27,29,99,10,10,12,28,12,52,30,12,28,28,28,10,28,53,10,10,28,10,100,29,12,12,54,30,29,30,100,20,18,11,101,99,2,2,1,34,64,80,30,30,98,11,29,11,55] (by decide +kernel)
def d6 := (((d6_0 ++ d6_1) ++ (d6_2 ++ d6_3)) ++ d6_4)
theorem p6 : LevelN true tar 6 d6 := (LevelN_append (LevelN_append (LevelN_append p6_0 p6_1) (LevelN_append p6_2 p6_3)) p6_4)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g7 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 82) (nx := toC16 d6) hs cfg p6 (by decide +kernel) rfl
def d7_0 : List (List Nat) := [[v5,v0,v1,v2,v3,v4],[v6,v0,v1,v2,v3,v4],[v1,v2,v7,v3,v4],[v8,v0,v1,v2,v3,v4],[v8,v1,v2,v3,v4],[v9,v0,v1,v2,v3,v4],[v10,v0,v1,v2,v3,v4],[v0,v1,v2,v11,v3,v4],[v12,v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_0 : LevelN true tar 7 d7_0 := g7 [59,3,0,4,1,60,61,1,2,5,5,2,62,6,6,63,0,0,59,0,0,64,5,5,65,0,66,5,7,67,7,68,59,5,0,8,1,69,70,1,2,71,3,72,3,3,2,2,73,6,6,74,59,0,0,0,0,75,3,3,76,3,9,77,9,78,1,1,1,1,0,0,0,0,10,10,10,10,79,11,11,80,0,12,0,10,10,1,10,10,10,1,1,1,1,10,10,10,10,10,10,0,0,0,0,10,10,10,10,1,13,61,81,70,82,0,10,2,12,12,2,83,6,6,84,64,0,75,0,1,0,0,0,0,0,12,12,12,12,85,0,11,0,86,87,1,12,1,88,89,90,91,92,0,0,10,12,12,12,12,12,12,93,11,11,94,1,1,1,1,12,12,12,12,95,11,11,96,12,12,1,12,12,12,1,1,1,1,1,97,12,12,12,12,6,14,62,98,73,99,1,100,83,1,2,15,15,2,0,16,65,0,0,85,15,15,0,0,6,0,101,15,6,15,6,102,6,103,1,11,6,1,2,14,14,2,0,17,0,11,14,14,6,0,0,0,11,14,1,1,104,0,70,0,18,18,1,1,105,1,19,1,11,11,20,105,1,18,2,18,18,2,106,6,6,107,61,0,0,108,1,21,105,18,2,20,20,2,109,110,6,111,6,112,113,114,1,1,20,20,1,105,1,1,11,11,1,20,1,115] (by decide +kernel)
def d7_1 : List (List Nat) := [[v0,v13,v1,v2,v3,v4],[v0,v1,v2,v3,v4,v14],[v15,v0,v1,v2,v3,v4],[v16,v0,v1,v2,v3,v4],[v0,v1,v2,v17,v4],[v0,v1,v2,v3,v4,v18],[v19,v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_1 : LevelN true tar 7 d7_1 := g7 [62,0,116,0,79,86,95,22,22,6,23,1,117,109,1,2,22,22,2,118,24,119,6,6,118,120,22,121,122,11,11,25,25,123,6,124,0,6,0,6,0,11,11,25,25,119,6,6,6,24,6,11,25,26,26,1,6,1,6,1,11,6,125,2,25,2,25,2,25,6,126,23,6,6,0,0,127,6,22,1,11,6,1,2,23,23,2,6,25,11,11,23,23,11,11,23,23,6,6,128,6,11,23,6,11,73,0,0,129,6,25,1,130,107,1,2,24,24,2,118,22,80,87,96,24,24,118,6,128,6,131,24,27,27,66,28,76,28,1,28,1,1,1,28,29,28,132,133,134,28,101,28,11,28,1,1,1,1,29,135,136,29,120,11,11,131,2,2,2,1,1,1,1,1,137,29,11,11,30,67,77,1,1,31,31,138,0,6,0,121,6,139,6,6,140,1,31,1,1,1,6,32,6,2,31,2,31,33,1,83,0,0,11,109,11,107,11,6,31,2,32,32,2,1,34,68,78,1,1,88,1,97,32,32,1,115,122,11,1,32,137,32,32,1,6,1,1] (by decide +kernel)
def d7 := (d7_0 ++ d7_1)
theorem p7 : LevelN true tar 7 d7 := (LevelN_append p7_0 p7_1)
def d8_0 : List (List Nat) := [[v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_0 : LevelN true tar 8 d8_0 := levelStep_fast (nl := 16) (nx := toC16 d7) [59,0,60,0,1,0,61,62,63,0,2,2,2,2,2,2,64,0,65,0,1,66,67,1,2,2,2,2,68,69,70,71,2,2,72,2,2,2,1,73,1,74,2,2,2,2] cfg p7 (by decide +kernel) rfl (by decide +kernel)
def d8 := d8_0
theorem p8 : LevelN true tar 8 d8 := p8_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 9 := lowSearch base p8 (by decide +kernel)
end C30
namespace C32
def tar : Nat := 0x3c7a30003c7a30
def roots : List Nat := [0,1,2,3,4]
def es : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xcccccccccccccccc,8,[0,2,3,4],false) := mkSlice (w := 2) base C16.base C16.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (0x5555555555555555,7,[1,2,3,4],false) := mkSlice (w := 0) base C28.base C28.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false) := mkSlice (w := 1) base C11.base C11.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xffff0000ffff,6,[0,1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2,3] 0 ((rowOf [0,2,3,1] 0 r) ^^^ 7)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [0,1,3,4] 0 ((rowOf [2,0,3,1] 0 r) ^^^ 10)) C25.base C25.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0x55005500550055,4,[1,2,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,4] 0 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s6 : SliceProp true roots tar (0x55000000550000,3,[1,2],false) := mkSlice (w := 16) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s7 : SliceProp true roots tar (0xff00ff00ff00ff00,5,[0,1,2,4],false) := mkSlice (w := 8) base C31.base C31.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s8 : SliceProp true roots tar (0xff000000ff00,4,[0,1,2],false) := mkSlice (w := 8) base C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s9 : SliceProp true roots tar (0x5555000055550000,4,[1,2,3],false) := mkSlice (w := 16) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s10 : SliceProp true roots tar (0xaaaa0000aaaa0000,4,[1,2,3],false) := mkSlice (w := 17) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s11 : SliceProp true roots tar (0xa0a0a0a0a0a0a0a,4,[1,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,3,4] 1 ((rowOf [1,0,2] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s12 : SliceProp true roots tar (0xaa00aa00aa00aa,4,[1,2,4],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,4] 1 ((rowOf [0,2,1] 0 r) ^^^ 2)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s13 : SliceProp true roots tar (0xcccc0000cccc,4,[0,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,2,3] 2 ((rowOf [0,1,2] 0 r) ^^^ 7)) C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s14 : SliceProp true roots tar (0xcc00cc00cc00cc00,4,[0,2,4],false) := mkSlice (w := 10) base C10.base C10.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s15 : SliceProp true roots tar (0x808080808080808,3,[3,4],false) := mkSlice (w := 3) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s16 : SliceProp true roots tar (0xcc000000cc00,3,[0,2],false) := mkSlice (w := 10) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s17 : SliceProp true roots tar (0xc0c0c0c0c0c0c0c,4,[0,3,4],false) := mkMapSlice (flip := true) (fun r => rowOf [0,3,4] 2 ((rowOf [1,0,2] 0 r) ^^^ 4)) C4.base C4.low (by decide +kernel)
set_option maxRecDepth 18000 in
def sl : List SliceD := [(0xcccccccccccccccc,8,[0,2,3,4],false),(0x5555555555555555,7,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0x55005500550055,4,[1,2,4],false),(0x55000000550000,3,[1,2],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xff000000ff00,4,[0,1,2],false),(0x5555000055550000,4,[1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xcccc0000cccc,4,[0,2,3],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x808080808080808,3,[3,4],false),(0xcc000000cc00,3,[0,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17
  exact absurd hs (by simp)
set_option maxRecDepth 18000 in
def cuts : List (Nat × List (Nat × Nat × Nat)) := ((((Packed.readCuts 40 (0,0,[0x400a400840020100,0x508250801e80061a,0x290014ad0010a108,0x394a114a094a0031,0x22a412b422b41080,0x588458825880548,0xb504b500b900bd0,0x2097a117a08496a1,0x4c414c402e422e])) ++ (Packed.readCuts 40 (0,0,[0x4d404e404f404c42,0x1e849e829a849a82,0xdc4220139093905,0x3905402806c0062,0x2088030088072088,0x7005011005015006,0xa42a0020aa0020a,0x15400515c0148440,0x2c08802c0a800a,0x5a1500105d00105f,0x3a0028be00b42200,0x260540380440051,0x4e80084f804c088,0x9a11009a15001]))) ++ ((Packed.readCuts 40 (0,0,[0x4f80124f80104f80,0x6e21500149d0014,0xc02a014c3e0039,0x380540058519054,0x2800c0d2b800d288,0x1a5300501f001a5,0x3e00ac3e00a43e0,0x400697401686c015,0x310d800d2f802d0f,0x1f001a5900661b00,0x353a01343600bc,0x86c006a7c02687c,0x7800d4c80530d805,0x641f00601f009e1,754656])) ++ (Packed.readCuts 40 (0,0,[0xf80500f802c0f80,0x981f009c1f00a4,0x4ca200a8ae00a4a2,0x5c01826c03894402,0x722a80502d80722,0x65f00669f00e4510,0x200c8a60148a6014,0x814c00914c01994,0x2980712980314c80,0x5a57005a5300e6,0x493600acbe00a4be,0x7c03914c02916c01,86333674806051604,0x25704e2570222570,0x605ccae01c4ae01c,14741])))) ++ ((Packed.readCuts 40 (0,0,[0x2a81334c80732b82,0xe2550226550426,0x44b201c0aa01c4aa,0x6403814c03815c02,0x732a80702880532,0x65900e45b005a590,0x10c40b60840b605c,0x4016a6401717c014,0x2e4f802d4f804c2e,0x5b02629d00a05b02,0x8cd3a0144be0948,0x197402897402997c,0x482134c817328805,0x299046299021a269,0xcd3208cd3204c])) ++ (Packed.readCuts 14 (0,0,[0x4c80724d804d4c80,9177624171184358,0x3c2d04250439393e,0x585c0a6954008880,2]))))
def pairs := (Packed.readCores 1 (0,0,[0]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[4,5,9,11,12,13,14,18,19,20,21],[0,1,2,3,6,7,8,10,15,16,17,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [16,32,512,2048,4096,8192,16384,262144,524288,1048576,2097152]
def qm : List Nat := [1,2,4,8,64,128,256,1024,32768,65536,131072,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 214 215 2097151 11 21 2097152 (mkRep 21 11) (2^(11*21)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
set_option maxRecDepth 18000 in
def code (v : Nat) : Nat × Nat := (bif Nat.testBit v 0 then (bif Nat.testBit v 1 then (bif Nat.testBit v 2 then (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (156,8) else (30,8)) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (100,10) else (95,10)) else (bif Nat.testBit v 9 then (84,10) else (79,10))) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (77,10) else (76,10)) else (bif Nat.testBit v 9 then (70,10) else (62,10))))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (60,10) else (58,10)) else (199,9)) else (bif Nat.testBit v 8 then (132,9) else (49,9))) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (37,9) else (36,9)) else (89,8)))) else (bif Nat.testBit v 5 then (85,6) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (23,8) else (bif Nat.testBit v 8 then (26,9) else (bif Nat.testBit v 9 then (50,10) else (139,10)))) else (bif Nat.testBit v 7 then (155,8) else (46,8))))) else (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (17,8) else (44,8)) else (bif Nat.testBit v 7 then (16,8) else (bif Nat.testBit v 8 then (142,9) else (bif Nat.testBit v 9 then (116,10) else (112,10))))) else (51,6)) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (162,8) else (38,8)) else (bif Nat.testBit v 7 then (12,8) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (108,10) else (103,10)) else (bif Nat.testBit v 9 then (83,10) else (72,10))))) else (bif Nat.testBit v 6 then (8194,7) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (71,10) else (65,10)) else (bif Nat.testBit v 9 then (57,10) else (52,10))) else (bif Nat.testBit v 8 then (198,9) else (197,9))))))) else (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (196,9) else (141,9)) else (bif Nat.testBit v 8 then (94,9) else (81,9))) else (bif Nat.testBit v 7 then (178,8) else (31,8))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (7,8) else (bif Nat.testBit v 8 then (64,9) else (193,9))) else (bif Nat.testBit v 7 then (34,8) else (21,8)))) else (bif Nat.testBit v 5 then (0,6) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (9,8) else (8,8)) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (133,9) else (130,9)) else (bif Nat.testBit v 8 then (80,9) else (75,9)))))) else (bif Nat.testBit v 4 then (33,5) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (176,8) else (22,8)) else (90,7)) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (157,8) else (35,8)) else (bif Nat.testBit v 7 then (10,8) else (bif Nat.testBit v 8 then (194,9) else (101,9)))))))) else (bif Nat.testBit v 2 then (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (1,5) else (11,5)) else (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (74,9) else (61,9)) else (54,8)) else (bif Nat.testBit v 7 then (53,8) else (41,8))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (29,8) else (28,8)) else (bif Nat.testBit v 7 then (25,8) else (24,8)))) else (2,5))) else (bif Nat.testBit v 3 then (6,4) else (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (5,8) else (163,8)) else (bif Nat.testBit v 7 then (47,8) else (45,8))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (42,8) else (39,8)) else (bif Nat.testBit v 7 then (32,8) else (bif Nat.testBit v 8 then (189,9) else (184,9))))) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (3,7) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (180,9) else (164,9)) else (bif Nat.testBit v 8 then (148,9) else (86,9)))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (177,8) else (161,8)) else (bif Nat.testBit v 7 then (158,8) else (27,8)))))))) else (bif Nat.testBit v 1 then (bif Nat.testBit v 2 then (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (13,5) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (18,8) else (bif Nat.testBit v 8 then (59,9) else (143,9))) else (bif Nat.testBit v 7 then (159,8) else (43,8))) else (bif Nat.testBit v 6 then (4,7) else (14,7)))) else (8193,4)) else (bif Nat.testBit v 3 then (19,4) else (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (135,9) else (129,9)) else (bif Nat.testBit v 8 then (126,9) else (82,9))) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (78,9) else (69,9)) else (160,8))) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (40,8) else (bif Nat.testBit v 8 then (63,9) else (166,9))) else (bif Nat.testBit v 7 then (48,8) else (bif Nat.testBit v 8 then (152,9) else (150,9))))) else (15,5)))) else (bif Nat.testBit v 2 then (8192,3) else (20,3))))
def inputs : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def pal := toC16 ([43520,21760,43690,65535,0,61440,65520,240,3840,61680,3855,65280,255,43680,21840,43770,43530,65295,49356,49344,52428,204,21845,61695,40960,2560,22000,43760,64240,44815,22015,43775,20480,1280,62960,24335,20720,35020,41200,4080,52416,12,16179,65472,65484,192,3084] : List Nat)
def v0 := Packed.words pal 6 48 [0x20c2041041000000,0xc28a28a20420418,0x2082071c71c6186,0x848648649221221,0x32c42c4284284109,0x860821621619619,0x300304304300300c,0x628629609609601,0x638e34d34d105105,0x1e20c20c18c18c71,0x31c31d041040f3cf,0x2492222220838838,0x31081080c80c8492,0x26a2641641631631,0x318c1cc1cb14b154,0x225a259641641631,0x118955455414b14b,0x210010039239231,90198]
def v1 := Packed.words pal 6 47 [72102135132869189,0xe48c48c20220220,0x52452572572491c9,0x34d14c94c92c12c0,0x7007006db6db69a,0xf80f02f02e80e8,0x204a84a84980981f,0xc68c6c60c60c40c,0x41e419c19c450450,0x4c344344acaaca3c,0x73c73c6386387987,0xc4222a22cf3cf38,0xcf0cf528528188,0x89094d34d222022,0x22544944aa12a112,0x2b6ab6d95d959449,0x6a6eb53b53552552,0x9269266166174d]
def bank := toC16 (v0 ++ v1)
def st := Packed.states inputs bank 7
def hh := Packed.hints code
def d5_0 := st 15 [0x49c7c0063a009a56,0x61c244622b49402b,0x44ac149c83a49905,0x2b0798569a0cac4d,0x27e6954f1f26969a,5041380020117]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 0) (nx := toC16 []) (hh 1 215 [1708]) cfg (LevelN_nil true tar 4) (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g6 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 15) (nx := toC16 d5) hs cfg p5 (by decide +kernel) rfl
def d6_0 := st 18 [0x61388392f10705e,0x7050800ec4071388,0x271c004e763e743,0x3e00b8003863b1e0,0x2e091000dcf07c,0xdc0131592802b24,32814138053]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := g6 (hh 93 215 [0x75457925c3c23af3,0x81540619ccbce4f,0xf1ff1f400aa0276,0x5e819d2b9732aea1,0x2adf3f3f3b035e2e,0x49e52aeb83627b9c,0xb8e6b2e3e3e3675,0xf04661108844233,0x36602ea0aa05d4a,25690201734309]) (by decide +kernel)
def d6_1 := st 18 [6357377020352092,0x43e00b4b40169796,0x71f00625e6000bcf,0x17888a2711104e7,0x4e22309c4609788c,0xf01271c024e2238,1016110]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_1 : LevelN true tar 6 d6_1 := g6 (hh 104 218 [0x7f61103c5b5fea5b,0x3ae21570f7ed703,0x6b5fe19c3d075dbf,0x3be977593e761abe,0x7a73980df9fbc5e8,0x66025994067300a5,0x7d8ded7a3befbef9,0x7df3afcba578997e,0x5719197f88f8ffff,0xcf97de8e8cafae,0x56eb6e22f7f9c1a1]) (by decide +kernel)
def d6_2 := st 18 [0x13812b24025c843e,0x405597218f94012b,0x15a5a5804b4b0097,0x20f89042b01625e0,0x48315a28f811c274,0x625e0490b808f970,4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_2 : LevelN true tar 6 d6_2 := g6 (hh 131 219 [0x63c1c1b5affbdbef,0x3b80bb83e2c19c7f,0x446220bb82817701,0x688c46711ef62311,0x3ed6bfef518ff87b,0x60d080cf82fbd1df,0x6ff60703c0ef0596,0x1dbedfbd1f801eff,0x1bedf06d4bdbf078,0x7ef4e652b18068cf,0x7edfe3bdb521c008,0xb521c0ec7fff7ff,0x7708300d283b5dd,0x7cfdfb8f80001b70,0xe349f0453bb0180]) (by decide +kernel)
def d6_3 := st 18 [0x917890e2b0d2456,0x65e2720b84a397a3,0x582932b13945e924,0x2638ac3499589872,0x4c1f4b1f05080cec,0x4b81c3033b1c064e,17193093057]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_3 : LevelN true tar 6 d6_3 := g6 (hh 133 220 [0x98b1bcbe1180694,0x735e735cc4148713,0x21f2e2632b197de5,0x40d080d09e6f3084,0x77efbf81b93c2818,0x78376034a7bd78bb,0x5defb8f78003600c,0x24c040d2811fd39f,0x7de771d10cc00f5e,0x2ba88406be77ce77,0x1e03005299085d4a,0x5f80e091f1fff1e2,0x50a8542dff3fb9c1,5286012]) (by decide +kernel)
def d6_4 := st 18 [0x419798032f24065c,0x2570a10b1da68fd8,0x59c3f9a3b9a370b3,0x2a52b85485d0a7cb,0x38e1a27501ecf1f8,0x3c6c9c70d938f1a2,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_4 : LevelN true tar 6 d6_4 := g6 (hh 57 225 [0x749ddceec07c62e3,0x60e18c8c1af1420d,0x479e040aa06fc468,0x550154119dde0f1b,0x683232ae8fffff8f,0xcaba3ffffe3da1a,107192]) (by decide +kernel)
def d6_5 := st 18 [0x393ce522751384e,0x4759a1cae7c3174f,0x7e99752062e9f0e1,0x3e5d3f54ba7ea174,0xf500b279f165d10,0x7122121b54872bd6,46757131721]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_5 : LevelN true tar 6 d6_5 := g6 (hh 54 226 [0x7ffff836e7f8ffff,0x451b40ffc788f8f8,0x69c06c40714173b,0x1dc6ee7c7820e38c,0x4ee3e06a4e771b97,0x3f350f9b9dc79dc7,0x69c072c607249cc,4591000]) (by decide +kernel)
def d6_6 := st 17 [0x121352592ed8485d,0x44712b4969071346,0x32ea8164fb43d4c3,0x5e31893d5dc2eabb,0x5e5cc4bcc1717ae8,0x5e1eb11c4f5ec4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_6 : LevelN true tar 6 d6_6 := g6 (hh 53 230 [0x5e867c78337fc1e3,0x5ddddddde8442bbb,0x191f9e86ee7305b4,0x6f5501401a7048c5,0x310aa809d0a3f5ef,5732215]) (by decide +kernel)
def d6 := (((d6_0 ++ d6_1) ++ (d6_2 ++ d6_3)) ++ ((d6_4 ++ d6_5) ++ d6_6))
theorem p6 : LevelN true tar 6 d6 := (LevelN_append (LevelN_append (LevelN_append p6_0 p6_1) (LevelN_append p6_2 p6_3)) (LevelN_append (LevelN_append p6_4 p6_5) p6_6))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g7 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 125) (nx := toC16 d6) hs cfg p6 (by decide +kernel) rfl
def d7_0 := st 9 [0x2802f04005e203e,0xbc0039780062f,0x32f00145e1200bc2,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_0 : LevelN true tar 7 d7_0 := g7 (hh 271 215 [0x32f39ae200571e4f,0x4410e25d8065da73,0x26580de75d7abda9,0x58a87cbcbcbcb01c,0x29df77f0bbf85dfc,0x3d54cbce6bfbfeb7,0x7fee1abddebee2f,0x3dfaaa06dcc21fe1,0x5cc374b8a5eadc05,0x25c3fa77eadd870d,0x5b86c5486d97aa61,0x73c07128014d556e,0x43870fbfef80de67,0x39aeeff83fa6f7fd,0x57b3c55bcfcfcf5e,0x769fd65e9fda0704,0x810a53d761e9f4f,0x5e97021c5f0810a6,0x3b3b5d75d8089170,0x7e77d3be9dcd6476,0x4030c7f863fc2d38,0x2625c089179ae0e3,0x7d9810e34ea74d3f,0x439870810e766e6,0x371fcfd55302145c,0x5a6b81373e1e6e6e,0x49dea7d3ec9f5fab,0x178fd70224c38408,0x7ae13a7c085170bd,0xbae0e78bae9]) (by decide +kernel)
def d7_1 := st 9 [0x71786802f0c005e,0x4bc447c0079780,0x72f010c5e0a04bc1,16]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_1 : LevelN true tar 7 d7_1 := g7 (hh 289 233 [0x75517521d751024c,0x5106cc5d47eaa2a2,0x165c1784178416a2,0x665d970582c160bc,0x7d74fd75c43cbb2e,0x3bbb8d93baebaf59,0x69aa9b097f84bf6a,0x5d61749faf9faf4b,0x3f024cb50f3d87ba,0x6816b8989a7f870a,0x6160da803ce41e5f,0x4baf54b89a7e9f87,0x4b897cff0e1cfda4,0x49789e4816b97eb8,0x2fd7a5d7a167f9fc,0x5af69cdaf1002b8f,0x7702115ec035ed39,0x15e41d0e5b52deea,0x77f2e0e0fa0589d0,0x552a9d43cea1e0c4,0x5f5523bc7c7efadf,0x6ecaee0ffdfb9e,0xe73d673d5eaf5ee,0x55f42aa40556eaa9,0x29d3aa40dc8c7578,0x3ea9855ef5aa1eaa,0xea98c5b86d8ea4d,0x56c0af3bd02c4029,0x4f5a6adfa74e9d5b,0x5456b778f8fdf43f,0x6add6c545efe78a8,12404971]) (by decide +kernel)
def d7_2 := st 9 [0x451784812f08025e,0x25e1804bc0459780,0x7808f2f011c5e1a0,4162]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_2 : LevelN true tar 7 d7_2 := g7 (hh 301 251 [0x9404ad780940587,0x83ca5e0204294f0,0x787be730f3987010,0x15f7de8c27bc5f57,0x5919c7e77232322b,0x6594e61f59489644,0x4f78fde8c09cb29,0x147f87a1faf0f8af,0x77f0f3a770e54343,0x43ede1fa6a1f1f61,0x43936868687c3ac,0x7de021a183ce4d0c,0x2e7f3ed9fbcb7a31,0x57acaf09e74e09ca,0x1227f3e13b0f78be,0x6a2fbd1df7e7ef02,0x695a886fe816e697,0x207b4bf4816a3db5,0x6bfeb3beb3beba5a,0x35e8daf6bfebf59c,0x7a89ef395f78bc2f,0x2620bf7731d95f7d,0xe76ca76c81e328c,0x51caf89efabe9aa9,0x2dc75ec2fb6b6a7b,0x781f03e729d38e40,0xa7e1f6272d957d6,0x7ce472b13d83de0b,0x4e0ee85fbefaabc0,0x4af4778af89e74e8,0x6fcfe48bf13fd6fd,0x7881725f57de2a2f,0x5bfbd81760f102e4,0x7b011c194b07339c,0x65818241c1b41fa]) (by decide +kernel)
def d7_3 := st 9 [0x39781062f020a5e,0x45e0428bc2411781,0x31f121f021c5e1a0,2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_3 : LevelN true tar 7 d7_3 := g7 (hh 290 262 [0x23f1030cf1030c,0x1027b8002ec0037e,0x18a7714bdc56ee1,0x2002ecf1f102ecf7,0x1cc80c048186002e,9853379774404150,0x3f1b031c63636630,0x66fef7e3e3e2dfb,0x2cce7205c97b030c,0x7e2be08c5ec54a51,0x3f16980c0603cfe,0x4646673207880fc4,0x262f72229cc819a4,0x40d33b303443b49c,0x344f1f103440354e,0x680e77b02606b920,0x7333903a06a80699,0x206d93793a1890d0,0x244cb008fc40db3c,0xdf240dd0c4c58c4,0x740e324f1d01bbb8,0x5fc7c437b5310394,0x3036c00739226261,0x503943d81c63af61,0x622644ccc370dfb6,0x36390e1f1bd89eda,0x6084c0020b3de66f,0x49e25ed4a55c425f,0x21d0043605d77551,0x1bc91c42c71c42b8,0x6f6f10af6f061ef3,0x42fbed74abf15eeb,24257]) (by decide +kernel)
def d7_4 := st 9 [0x19782832f04065e,0x65e120cbc1c19783,0x6c7032f0d065e140,8290]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_4 : LevelN true tar 7 d7_4 := g7 (hh 277 280 [0x17265fb2f2fb97d,0x18e0db0304db0304,0x7f7f00d339cf7fe0,0x77dfbefd08a41efe,0x6d818a01867bb0f7,0x77e0008c4db0314,0x7580df6409006380,0x1c02ec1b03637d1b,0x30400639b7b606,6765913924240148,0x567b3f3f3f3fb9fd,0x76f6fbfefdbfcf08,0xc13c06281bbff6d,0x4720f4cfa6d3f48,0x758033b11d9d9d8,0x7b6d349cec0ed0ec,0x793399036d27db49,0x6b2793898f4e640e,0x4dcdcdcd81da4d81,0x13edede4e0689362,0x64e93cfc04c0f127,0x5dddde6733390327,0x40f300db1dc22d03,0x4afc3b81ea3bbabb,0x1a73b606f9b606f,0x798237903dc9132c,0x3d8781ea07bac2c0,0x61e117803c3e176a,0x113138df6f6e370d,0x338de37037c007c9,0x7b1b5a5d3b5b3226,0xd17268154d681]) (by decide +kernel)
def d7_5 := st 9 [0x2f951f941f840e57,0x614216c2842b8508,0x52e5e0a58bc10597,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_5 : LevelN true tar 7 d7_5 := g7 (hh 149 290 [0x1f67ab4b1de03fc,0x25ece63f3b937d7b,0x340ac1012b04042f,0x8393f6aa2dfde4d,0x7d297adc5e8d7cb8,0x7c9a0868dc5d75e2,0x1ad689cc7e60808d,0x236f35a0f2d1836e,0x78ccd04446846223,0x781133c05555780f,0x6cb65c1b4115006a,0x27b813c4ff77a87e,0x4046404640464046,0x2850d8159f554123,0x8c808c9ee1fbd68,0x2462789e2789fdc0,5673836885584725]) (by decide +kernel)
def d7_6 := st 9 [0x4396c2872f850c57,0x45f1214b624297c2,0x11f981f85145b0a2,3]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_6 : LevelN true tar 7 d7_6 := g7 (hh 156 296 [0x35b5dbd381f635ad,0x1f635bb455c80aa,0x4f781132e55e15cf,0xaaaa02bb71c07d,0x39a610b76913bab9,0x8218e0dd5f9bbee,0x4890008000123012,0x439b61024a487dc8,0x418e01210404009a,0x697b5d02aa65a093,0x66f5cdeb6a9b968b,0x4504a812b2aaa435,0x4255d612e94a0bde,0x17123595af825e2a,0x4c24120009bd33a,85]) (by decide +kernel)
def d7_7 := st 9 [0x313cd862f1a0c5e,0x13ce8fce0bce0fce,495982002032390]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_7 : LevelN true tar 7 d7_7 := g7 (hh 253 301 [0x5404d404cc1b04cc,0x7360da09a809a809,0x63a95b9835ac1ade,0x6a0d826a34535ad0,0x4c04cc04cc04cc04,0x1ad60d6fbb72da09,0x5a29ad68d8a95b98,0x791edff096cff6c7,0x34d6b70f0f0f0c25,0x1a29ad681550220,0x46e08f083c1ff1e,0x47c32f474a0bdff,0x5fc10d0366daf0eb,0x561acdd9e850d5c5,0x63f0f0f0f0da8b04,0x47ff837a47ffc7ff,0x7f68f6ff8f07c4ff,0xd9b45874d78f87,0x345f7ad294aded0a,0x1e1b624d7935175d,0x1904ba1936b80aac,0x30303030213095cd,0x56b40aac31874d6b,0xcaba06060605a29,0x195719037e571957,86301669241784268,0x91458f2d034d78f,0x1c11a9c267059e2a,341272]) (by decide +kernel)
def d7_8 := st 9 [0x4317c3862d870c57,0x65d0c28b624316c4,0x423f403f3e3d3e1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_8 : LevelN true tar 7 d7_8 := g7 (hh 211 309 [0x2d03fc6b5a1258cd,0x50472230444a6b93,0x655408995541269e,0x77220550008a8df5,0x4003453b049e4cc,0x48c1000084c81209,0x16a0b65a09380000,0x4a35ad048c686b5b,0x5c5c79c0025ad904,0x7bde0944f5638773,0x1369ef7af7ef0bc2,0x73b8f3b8f3b8f3f8,0x5471e771070ce771,0x11d9ce10a8e3ce0f,0x43870ef0e61c39c4,0x61c13481289e6109,0x66a11f98bc2f3084,0xa585e97a11e9350,0x66f2ad302b052cac,0x7d1c5977ca7e90aa,0x75d75faff4a5eceb,0x41072609781abf3a,5386949120713]) (by decide +kernel)
def d7_9 := st 9 [0x510fc5872f880e5f,0x225217448827a31f,81920085648986639]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_9 : LevelN true tar 7 d7_9 := g7 (hh 211 319 [0x52cf15095c09dc95,0x3d813c9aa6eafc84,0x4bdaed579b3c5642,0x7014f014f264b45e,0x5de4d6d60a795829,0x264cc82a24c8e45d,0x29417bd06e352e05,0x3e2c1552bac1553a,0x2e2902ae4821a0eb,0x2a02aa4c800ac86a,0x48c1c7023c89ad05,0x63348a415d2415b1,0x71e0f1ce63f39057,0x3b0a0410ab7f7fc1,0x314e6298aeeeeee7,0x71e0f1e0f1e0f1ce,0x64c1e3c10724e3c1,0x11f9c610b983c60f,0x713309feedfdff04,0x4de04a609fe6fef,0x369cdaeeee6ff762,0x675bfaa89a0ad937,0x6641671a2057498f,0x210a2c1686742214,0x26416b00696cce87,2853470938]) (by decide +kernel)
def d7_10 := st 9 [0x1fa61fa51f891c4f,0x291f8b144f503f4e,47719601215]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_10 : LevelN true tar 7 d7_10 := g7 (hh 281 328 [0x4398a6e865a03673,0x2da051a4c16d07e7,0x1d54e416f0005b40,0x8839678225e97ad,0x2c1072b041cf5efc,0x154290a77df9f697,0x62c10119ebf3f001,0x2cef68a52d7673d1,0x40b994e09595d609,0xbc3c3ad19bd259b,0x17501cd2817519e9,0x39414882aa854050,0x5ed741fb28177017,0x2ae251289005a2f4,94907376135232226,0x3a2129bb38a6a2c7,0x41fd3d1188f8bd2f,0x6def957f2afe5ebd,0x7c822dc1573e5f2a,0xcf8b6b083434720,0x28525b39e8d7c14b,0x749990a54682be48,0x697b5daa460e780a,0x7a02fa02fa4c968b,0x4b09fcaac17d2b05,0x1a999374cc869e6e,0x3a0a886b45d03033,0x305fc9900a0bd2f4,0x160bf80bf9582fe5,0x55c294d3d7c12f1,0x409133e00c086a5c,0x3780b79320b592d6,10336260673]) (by decide +kernel)
def d7_11 := st 9 [0x5a3f583b583f563d,0xd5c5e1a309eb476,7353781804638]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_11 : LevelN true tar 7 d7_11 := g7 (hh 257 331 [0x46061c62dc0e065b,0x59d9e59d9d9fc0c3,0x74c2dc0cb7032db3,0x65b08048196e060,0x73333e03d0392dcc,0x5500ffb03fee6659,0x77dcc97a5e840603,0x1e4a5e03d5beeb08,0x2a653d7edc10702,0x6fb7dbedf66e557f,0x20500ffb0383ae7e,0x7207fd81ff607fd8,0x7b1e1e78efb03cfe,0x35d683d297a51e5,0x44f953dbe2c15725,0x7c1e0606555fda0a,0x50665183b237e0ed,0xf25b3e686a0a0a0,0x20c1dbedf83ccc85,0x28f267cd0d414141,0x6c83a0a0a0a0ccc8,0x707081c6fc1dbe0e,0x47948e82df983cb7,0x44064490644aaaa0,0x28d520c992d5320c,0x65c77771b22fe419,0x4c80cc80cc80cb80,0x497a5e9aa9819901,0x23b9882ff6541ebc,0x4065c065c0664066,0x6afa6aa460cb80cb,0x10a30a7cab1bcbf7,437]) (by decide +kernel)
def d7_12 := st 9 [0x27b11f8d625f603f,0x63999787322f0d1c,0x3c713da8fda0f]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_12 : LevelN true tar 7 d7_12 := g7 (hh 224 338 [0x24111a3077c2f4bd,0xb6bc9e55bcab790,0x92a38151014f12d,0x423c9b36d6ae2c10,0x21e94bd6aa0a8c0a,0x702fa0e9bd486bae,0x61256be0a59aa966,0x1084860432041203,0xa940a6c9ceaa43,0x155555971a832248,0x19b02a5281930193,0x7845e00fb53d87c8,0x270b757585836a00,0x6270b85bb8515c4c,0x46c4f6eb0b0f5c05,0x54f60f782c421d05,0x66234af13133ddad,0x52f476f02f133d9e,0x9795825e0001417,0x53db82fe04715fac,0x15a5eea84a6f2a52,0xd2b04340002f5bd,0x253db82ae62db582,0x6ab5178786d95055,0x248014e921ad0d0d,0x322066c066c99065,0x7819b019b2a81932,10]) (by decide +kernel)
def d7_13 := st 2 [1849650239]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_13 : LevelN true tar 7 d7_13 := g7 (hh 58 339 [0x308173264422f4bd,0x49bab05ccac1732b,0x641c0959374b99aa,0x17a5e8a4a4aafe0a,0x2c1792b05e499462,0x570722e24960a893,0x996d03022abf82]) (by decide +kernel)
def d7 := ((((d7_0 ++ d7_1) ++ (d7_2 ++ d7_3)) ++ ((d7_4 ++ d7_5) ++ (d7_6 ++ d7_7))) ++ (((d7_8 ++ d7_9) ++ (d7_10 ++ d7_11)) ++ (d7_12 ++ d7_13)))
theorem p7 : LevelN true tar 7 d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append p7_0 p7_1) (LevelN_append p7_2 p7_3)) (LevelN_append (LevelN_append p7_4 p7_5) (LevelN_append p7_6 p7_7))) (LevelN_append (LevelN_append (LevelN_append p7_8 p7_9) (LevelN_append p7_10 p7_11)) (LevelN_append p7_12 p7_13)))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g8 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 119) (nx := toC16 d7) hs cfg p7 (by decide +kernel) rfl
def d8_0 := st 9 [0x63e043e023e003e,0x1c7e187e147e107e,16636]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_0 : LevelN true tar 8 d8_0 := g8 (hh 458 215 [0x5dece18fdc3870e1,0x33333333c7c3def5,0x6f4239423ce66666,0x333c79c52958a5c3,0x35c7f16666666666,0x1669294a59669666,0x5bdbeedf4a52958b,0x6df8f7ac91fbb7b7,0x5cb34cb34b3333c7,0x72cb07dcb4b4b4b4,0x99707970796583e,0xf2c1cb20f2e0c1b,0x5a5c183ee6583c64,0x474bad2d2d2eb4b4,0x66b0a5a39bd4ecd7,0x824f040e3599a44,0x37b7b71785e6689a,0xd99efddefddef6f,0x6b77dc1cd3bbdfb8,0x5dee562f777dcbdd,0x1edfb81f93dc1e53,0x5ededebb7b7b7ada,0x504260422041e5bd,0x198043e0e0874666,0x548a14021b29e833,0x58ca5663e8dcd306,0x27ae9e9e9fbd61b2,0x6ca4b081c6d3d3d7,0x52c19accc25b6e10,0xc6d8c6e9e9e9e9d,0x39e318db1836a0db,0x307ec1b079c631b0,0x10d941038d78f4ec,0x39f428066b335998,0xe1c3bb9e51528af,0x1d18730eac75758e,0x64b0824f5b843e04,0x63870e1d226f30a7,0x4541b733c573c573,0x3d20ae783a20ae7,0x1279e38e1507f4cf,0x7c08f4087c087408,0xbc2f3084c120811,0x49407b4f95959595,0x3c069e501ecf69e5,0x69e020dc94f01a,0x2a0334f901a783a6,0x656b959595ae5656,0x65a665a6655665e3,0x2479690944686eac]) (by decide +kernel)
def d8_1 := st 7 [0x183f163f143f123f,66512811340926]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_1 : LevelN true tar 8 d8_1 := g8 (hh 488 301 [0x113b913b7f7f7f7f,0xea92277220dd877,0x441ff0ec1eb244ec,0x3f9647a76591e9dc,0x56fefeff5bfb34c7,0x486044604420ab7f,0x65a7212c92209140,0x24d852d39b4ceacc,0x3e2acd841279308a,0x5ecd950ca87d9b09,0x32aaab5aad6aaaaa,0x411b8d61041a3656,0x55555557f097c9b0,0x60de93687368736a,0x6d10e6c1d710e6d0,0x35e3aaa184024d83,0x6441238d089c0894,0x27e6739969097c9c,0x5eca7cb9f29673fd,0x75756bd5af575757,0x4accb4ccb4ccbfcc,0x7a7f3e9fd5d5d5d5,0x499f4fe7c1bf13f9,0x7573f29f9cfa7c1d,0x479094c002151e3,0x33b3b3cb047909b4,0x3a5d51d251d25167,0x228974bb3d512c9,0x5251076cd251d207,0x2d9eb28ecfa52a33,0x6563b3d6ced2cecf,0x4f80f4cb4b4b4b4c,0x4e8cc9a847909849,0xbb9717171704796,0x17731070c7731773,0xee0f7862ee0ee86,0x6e531eb75dcc4203,0xbaba8e5c56298f5,0x4d339c8aa8559717,0x7f25982372822929,0x4686a27466658484,0x14ad625b1ef583c2,0x6b59ad66a6a6bd0f,0x49e4d8041a4cd4,0x4d4d4b828d033ccb,0xa07d887d8879a9a,0x310f077cb10fb107,0xe6b6210281e0f89,0x664cc263273e03d3,0x7ec94b4851a09909,0x51ef6648a5f2964b,0x333a3a35e8d7a3a3,0x7459e64ba65a665a,0x245f922fc968e8e8,0x207842fc917c1c72,0x9e3e897e64a4bf2,0x90a5c48f22aa]) (by decide +kernel)
def d8 := (d8_0 ++ d8_1)
theorem p8 : LevelN true tar 8 d8 := (LevelN_append p8_0 p8_1)
def d9_0 := st 1 [31]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_0 : LevelN true tar 9 d9_0 := levelStep_fast (nl := 16) (nx := toC16 d8) (hh 34 215 [0x74add2f4bdaebaeb,0x199e3d656eb17ac5,219902325555]) cfg p8 (by decide +kernel) rfl (by decide +kernel)
def d9 := d9_0
theorem p9 : LevelN true tar 9 d9 := p9_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 10 := lowSearch base p9 (by decide +kernel)
end C32
namespace C33
def tar : Nat := 0x703666007036660
def roots : List Nat := [0,1,2,3,4]
def es : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9),(4,0,16)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (0xff00ff00ff00ff,8,[0,1,2,4],false) := mkSlice (w := 0) base C16.base C16.low (by decide +kernel)
def sl : List SliceD := [(0xff00ff00ff00ff,8,[0,1,2,4],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  exact absurd hs (by simp)
def cuts : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,0)]),(0,[(1,1,0)]),(0,[(3,1,0)]),(0,[(2,1,0)]),(0,[(0,2,0)]),(0,[(1,2,0)]),(0,[(3,2,0)]),(0,[(2,2,0)]),(0,[]),(0,[(0,3,0)]),(0,[(1,3,0)]),(0,[(3,3,0)]),(0,[(2,3,0)]),(0,[(0,2,1)]),(0,[(1,2,1)]),(0,[(3,2,1)]),(0,[(2,2,1)]),(0,[(0,3,1)]),(0,[(1,3,1)]),(0,[(3,3,1)]),(0,[(2,3,1)]),(0,[(0,3,2)]),(0,[(1,3,2)]),(0,[(3,3,2)]),(0,[(2,3,2)])]
def tabs : Tabs := (cuts.map (mkCut true sl),[], [[]],[5,6,9,10,13,14,16,17,24,25,26],[0,1,2,3,4,7,8,11,12,15,18,19,20,21,22,23,27,28,29,30,31])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [32,64,512,1024,8192,16384,65536,131072,16777216,33554432,67108864]
def qm : List Nat := [1,2,4,8,16,128,256,2048,4096,32768,262144,524288,1048576,2097152,4194304,8388608,134217728,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 25 25 2097151 11 21 2097152 (mkRep 21 11) (2^(11*21)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
def v0 : Nat := 0xaaaaaaaaaaaaaaaa
def v1 : Nat := 0xcccccccccccccccc
def v2 : Nat := 0xf0f0f0f0f0f0f0f0
def v3 : Nat := 0xff00ff00ff00ff00
def v4 : Nat := 0xffff0000ffff0000
def d8_0 : List (List Nat) := [[v0,v1,v2,v3,v4]]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_0 : LevelN true tar 8 d8_0 := levelStep_fast (nl := 0) (nx := toC16 []) [0,1,2,3,4,5,6,7,8,8,8,8,9,10,11,12,13,14,15,16,8,8,8,8,17,18,19,20,8,8,8,8,8,8,21,22,23,24,8,8,8,8] cfg (LevelN_nil true tar 7) (by decide +kernel) rfl (by decide +kernel)
def d8 := d8_0
theorem p8 : LevelN true tar 8 d8 := p8_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 9 := lowSearch base p8 (by decide +kernel)
end C33
namespace C34
def tar : Nat := 0x7f003c7a7a7a30
def roots : List Nat := [0,1,2,3,4,5]
def es : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,1,17),(5,2,34)]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem base : baseOK tar roots es = true := by decide +kernel
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s0 : SliceProp true roots tar (3422552064,3,[0,2],false) := mkSlice (w := 26) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s1 : SliceProp true roots tar (730144440320,3,[1,2],false) := mkSlice (w := 33) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s2 : SliceProp true roots tar (8830452762632,3,[3,5],false) := mkSlice (w := 3) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s3 : SliceProp true roots tar (0xff00ff00000000,6,[0,1,2,4],false) := mkSlice (w := 32) base C3.base C3.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s4 : SliceProp true roots tar (16711935,6,[0,1,2,4],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2,4] 0 ((rowOf [0,2,3,1] 0 r) ^^^ 7)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s5 : SliceProp true roots tar (0xaaaa0000aaaa,7,[1,2,3,5],false) := mkSlice (w := 1) base C11.base C11.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s6 : SliceProp true roots tar (0x303030303030303,5,[0,3,4,5],false) := mkSlice (w := 0) base C12.base C12.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s7 : SliceProp true roots tar (0xcccc0000cccc0000,6,[0,2,3,5],false) := mkSlice (w := 18) base C13.base C13.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s8 : SliceProp true roots tar (365072220160,3,[1,2],false) := mkSlice (w := 32) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s9 : SliceProp true roots tar (0xcccc0000cccc,8,[0,2,3,5],false) := mkSlice (w := 2) base C16.base C16.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s10 : SliceProp true roots tar (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false) := mkSlice (w := 0) base C21.base C21.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s11 : SliceProp true roots tar (75058848482372,5,[2,3,5],false) := mkSlice (w := 2) base C14.base C14.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s12 : SliceProp true roots tar (0xcc00cc00cc00cc,6,[0,2,4,5],false) := mkSlice (w := 2) base C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s13 : SliceProp true roots tar (0xff00ff00ff00ff,9,[0,1,2,4,5],false) := mkSlice (w := 0) base C26.base C26.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s14 : SliceProp true roots tar (0x55005500550055,6,[1,2,4,5],false) := mkMapSlice (flip := true) (fun r => rowOf [1,2,4,5] 0 ((rowOf [0,1,2,3] 0 r) ^^^ 13)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s15 : SliceProp true roots tar (65535,6,[0,1,2,3],false) := mkMapSlice (flip := false) (fun r => rowOf [0,1,2,3] 0 ((rowOf [0,2,3,1] 0 r) ^^^ 7)) C22.base C22.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s16 : SliceProp true roots tar (0x5555555555555555,9,[1,2,3,4,5],false) := mkSlice (w := 0) base C30.base C30.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s17 : SliceProp true roots tar (13369344,3,[0,2],false) := mkSlice (w := 18) base C0.base C0.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s18 : SliceProp true roots tar (0xffff0000ffff,10,[0,1,2,3,5],false) := mkSlice (w := 0) base C32.base C32.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s19 : SliceProp true roots tar (0xcccccccccccccccc,9,[0,2,3,4,5],false) := mkSlice (w := 2) base C33.base C33.low (by decide +kernel)
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem s20 : SliceProp true roots tar (93823560602965,7,[1,2,3,5],false) := mkSlice (w := 0) base C28.base C28.low (by decide +kernel)
set_option maxRecDepth 18000 in
def sl : List SliceD := [(3422552064,3,[0,2],false),(730144440320,3,[1,2],false),(8830452762632,3,[3,5],false),(0xff00ff00000000,6,[0,1,2,4],false),(16711935,6,[0,1,2,4],false),(0xaaaa0000aaaa,7,[1,2,3,5],false),(0x303030303030303,5,[0,3,4,5],false),(0xcccc0000cccc0000,6,[0,2,3,5],false),(365072220160,3,[1,2],false),(0xcccc0000cccc,8,[0,2,3,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(75058848482372,5,[2,3,5],false),(0xcc00cc00cc00cc,6,[0,2,4,5],false),(0xff00ff00ff00ff,9,[0,1,2,4,5],false),(0x55005500550055,6,[1,2,4,5],false),(65535,6,[0,1,2,3],false),(0x5555555555555555,9,[1,2,3,4,5],false),(13369344,3,[0,2],false),(0xffff0000ffff,10,[0,1,2,3,5],false),(0xcccccccccccccccc,9,[0,2,3,4,5],false),(93823560602965,7,[1,2,3,5],false)]
theorem slOK : ∀ s ∈ sl, SliceProp true roots tar s := by
  intro s hs
  unfold sl at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20
  exact absurd hs (by simp)
set_option maxRecDepth 18000 in
def cuts : List (Nat × List (Nat × Nat × Nat)) := ((((Packed.readCuts 40 (0,0,[0x706050403020100,0x1a5a921816141210,0x2524a5143c38a110,0x7248899280826a51,0x6454d502b4d284d2,0x2925e920a929c925,0x4a54039365cae413,0x27c915a1942185a2,149])) ++ (Packed.readCuts 40 (0,0,[0x104d07902c494f52,0xa68a3240ea09aa5,0x3412414934253431,0x2a6c80a18c806a4a,0x74e8d370e8d0a4d3,0x29a652066a062a06,0x135482d401140193,0x324a8a928a69828,0x2b534d528a174d90,0x1aa4a41c9d1aa6a4,0x4254ae40dca23539,0x392928a8282915a]))) ++ ((Packed.readCuts 40 (0,0,[0x104d10904c4d0c4d,0x20a024e657129a61,0x3a24a92549404d40,0x528a538a9092998a,0x370a8d34098d524,0x2a6282a652608172,0x640401240254a342,0x4a95c99a88482b03,0x68d374d90323390,0x20aa09200ca51aaa,0x48ae3544ae36501e,0x4c82b38c94a14c82,0x1173290173390972,43473])) ++ (Packed.readCuts 40 (0,0,[0x4f134a0b4451078e,0x1a12511aae0d1a50,0x294a3428ae3424ae,0x4468b82480a94468,0x551288d97288d952,0x20f202a571a50a51,0x640dc42401d4a414,0x4ba7c928a6c90a14,0x5190553290515092,0x189a1d1a501d1a6c,0x164e58164cb134b5,0x2882484b8248288,0x70b90350b9004529,0x320aa21206417212,83028645258])))) ++ ((Packed.readCuts 40 (0,0,[0x5392557292514f92,0x12626120aa6120a4,0x38ae34a03234193a,0x746aa87468729468,0x3524c524e4f8d570,0x69a9a9a5e9a1a9ae,0x241441a4e541a4d3,0x1b85c82a83c82b02,0x5192351390940b90,0x202e5720eaa724ec,0x51464158c6405cc2,0x7c68385c82802c48,0x5510c8d0c2b8d282,0x29b1aa25f1aa21d1,341042004])) ++ (Packed.readCuts 13 (0,0,[0x4e8d4c528d0c528d,0x1a6a1d1a1ce524a4,0x5cbe3554be3454be,0x6469ba646a717c6a,95975070305408212]))))
def pairs := (Packed.readCores 6 (0,0,[0x249849209b041848,0x608308f04444479d,0x2088f38824124026,0x24804d820c20025,0x18220223ce3cb209,0x2092013608308009,5243059643034754,0x5904804da25820c2,0x400498220223ce3c,0x1641201368960830,545846159]))
def tabs : Tabs := (cuts.map (mkCut true sl),(pairs.map fun q => (tar,q)), [[]],[4,5,9,11,12,13,14,17,19,20,21,22,25,27,28,29,30,34,35,36,37,48,49,50,51,52,53,54],[0,1,2,3,6,7,8,10,15,16,18,23,24,26,31,32,33,38,39,40,41,42,43,44,45,46,47,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem tabOK : TabsP true roots tar tabs := mkTabsP (cutsGood slOK (by decide +kernel)) (by decide +kernel)
def pm : List Nat := [16,32,512,2048,4096,8192,16384,131072,524288,1048576,2097152,4194304,33554432,134217728,268435456,536870912,1073741824,17179869184,34359738368,68719476736,137438953472,281474976710656,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,9007199254740992,0x40000000000000]
def qm : List Nat := [1,2,4,8,64,128,256,1024,32768,65536,262144,8388608,16777216,67108864,2147483648,4294967296,8589934592,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,0x80000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem cfg : DagCfg true roots tar es tabs 213 219 68719476735 28 36 68719476736 (mkRep 36 28) (2^(28*36)-1) pm qm (toC16 tabs.cuts) (toC16 (tabs.kws.map mkSignedM)) := mkDagCfg base tabOK (by decide +kernel)
set_option maxRecDepth 18000 in
def code (v : Nat) : Nat × Nat := (bif Nat.testBit v 0 then (bif Nat.testBit v 1 then (bif Nat.testBit v 2 then (1,3) else (bif Nat.testBit v 3 then (3,4) else (bif Nat.testBit v 4 then (8192,5) else (5,5)))) else (0,2)) else (bif Nat.testBit v 1 then (bif Nat.testBit v 2 then (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (15,8) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (40,11) else (bif Nat.testBit v 11 then (71,12) else (70,12))) else (bif Nat.testBit v 10 then (43,11) else (bif Nat.testBit v 11 then (69,12) else (295,12)))) else (20,9))) else (11,7)) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (16,8) else (bif Nat.testBit v 8 then (21,9) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (45,11) else (44,11)) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (75,12) else (74,12)) else (bif Nat.testBit v 11 then (73,12) else (72,12)))))) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (30,10) else (bif Nat.testBit v 10 then (46,11) else (49,11))) else (bif Nat.testBit v 9 then (31,10) else (bif Nat.testBit v 10 then (48,11) else (47,11)))) else (bif Nat.testBit v 8 then (22,9) else (bif Nat.testBit v 9 then (32,10) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (262,12) else (260,12)) else (bif Nat.testBit v 11 then (228,12) else (84,12)))))))) else (6,5)) else (bif Nat.testBit v 4 then (8194,5) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (12,7) else (13,7)) else (8,6)))) else (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (17,8) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (83,12) else (82,12)) else (bif Nat.testBit v 11 then (81,12) else (80,12))) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (79,12) else (78,12)) else (bif Nat.testBit v 11 then (77,12) else (76,12)))) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (52,11) else (51,11)) else (bif Nat.testBit v 10 then (50,11) else (bif Nat.testBit v 11 then (464,12) else (463,12)))))) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (23,9) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (323,12) else (309,12)) else (bif Nat.testBit v 11 then (305,12) else (259,12))) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (241,12) else (90,12)) else (bif Nat.testBit v 11 then (89,12) else (88,12))))) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (87,12) else (86,12)) else (55,11)) else (bif Nat.testBit v 10 then (54,11) else (53,11))) else (24,9)))) else (10,6)) else (7,5)) else (4,4))) else (bif Nat.testBit v 2 then (2,3) else (bif Nat.testBit v 3 then (bif Nat.testBit v 4 then (bif Nat.testBit v 5 then (9,6) else (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (25,9) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (85,12) else (486,12)) else (56,11)) else (33,10))) else (18,8)) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (26,9) else (27,9)) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (390,12) else (342,12)) else (bif Nat.testBit v 11 then (338,12) else (334,12))) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (318,12) else (303,12)) else (bif Nat.testBit v 11 then (302,12) else (291,12)))) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (285,12) else (284,12)) else (bif Nat.testBit v 11 then (283,12) else (281,12))) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (264,12) else (519,12)) else (bif Nat.testBit v 11 then (226,12) else (223,12)))))))) else (bif Nat.testBit v 5 then (bif Nat.testBit v 6 then (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (219,12) else (97,12)) else (bif Nat.testBit v 11 then (96,12) else (95,12))) else (bif Nat.testBit v 10 then (bif Nat.testBit v 11 then (94,12) else (93,12)) else (bif Nat.testBit v 11 then (92,12) else (91,12)))) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (58,11) else (57,11)) else (36,10))) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (35,10) else (39,10)) else (bif Nat.testBit v 9 then (38,10) else (37,10)))) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (34,10) else (bif Nat.testBit v 10 then (68,11) else (67,11))) else (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (66,11) else (65,11)) else (bif Nat.testBit v 10 then (64,11) else (63,11)))) else (bif Nat.testBit v 8 then (bif Nat.testBit v 9 then (bif Nat.testBit v 10 then (62,11) else (61,11)) else (bif Nat.testBit v 10 then (60,11) else (59,11))) else (bif Nat.testBit v 9 then (42,10) else (41,10))))) else (bif Nat.testBit v 6 then (14,7) else (bif Nat.testBit v 7 then (bif Nat.testBit v 8 then (29,9) else (28,9)) else (19,8))))) else (8193,4)))))
def inputs : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
set_option maxRecDepth 18000 in
def pal := toC16 ([17476,64250,20560,65450,43690,65535,0,21845,49344,3084,204,52428,65520,240,61680,3855,65280,255,62708,45232,65348,48059,51400,250,35980,65360,44975,52360,61600,3850,34952,41120,2570,170,62965,65365,60138,65472,192,16191,44718,1028,65292,12,62451,68,61692,61488,65331,61166,64764,12336,65484,65530,21840,52416,15,43770,52236,65295,13107,43520,21760,52224,61440,3840,61695,244,65456,3844,64507,48048,20303,47872,65480,200,12850,52228,64000,65420,140,52288,16448,56540,24415,44800,64760,3148,49348,10794,2056,41634,136,63736,65416,43680,10,43530,19532,65440,50372,65290,65525,245,54741,23901,22005,234,63,21824,65343,49087,32896,53199,49152,16128,49407,174,65284,65523,43694,3072,62208,3598,65278,65532,252,65328,13104,52476,13056,34956,43695,80,65455,160,35020,62960,41200,56780,56797,43775,43758,3276,53196,49356,64752,20224,65359,64496,64050,14906,1228,65395,16588,20700,43648,43682,43554,17612,64240,8738,514,15420,54720,32960,64256,23820,2060,64716,62448,16176,44815,24335,63740,28720,28784,30515,30583,50368,19468,24320,17408,20480,1280,1285,43760,4044,4080,16179,15934,51914,49858,20720,65408,32575,32639,2560,35532,35466] : List Nat)
def v0 := Packed.words pal 8 48 [72340172821233664,0x606060604040404,0x1c1c181814141010,0x4848484840404040,0x30b06060a0a0a0a0,0x1818180c0c16161,0x381818343434343,0x307070282870707,0x1005100f0f060606,0x220c0c0a0a20200a,0x4c4c4c4848484844,0x280000a0a0a0a098,0x6161615150606050,0x20c0c2e2e2e2e2c2,0x606018180404040,72352866807614476,0x1b1b1a1a06060505,0x3a3a383838383636,0xc0c0c0c18187474,0x78f85858f0f03030,0x1210f0f20200e0e1,0x41c3c3c161622224,0x407c7c383888883,0x1292121212119188,2434341]
def v1 := Packed.words pal 8 48 [0x808060626262626,0xc0c10100a0a1010,0x20a0a0a09c9c1818,0x5151515149494949,0x10906062b2b2b2b2,0x40c12120a0a12121,0x4b4b4b4b0b018181,0x1797979717171716,0x50a0a0a0a06062f,0x600c0c0c0c14140a,0x483838c4c41010c0,0x2080819998707191,0x6323204043131343,0x68681c1c66661c1,0xd8d8d4d4d4d4404,0x3031b9b9b9b9b1b,0xc0c05050c0c0c0c,0x727270700c0c0c0c,0x1818e8e8e8e8e4e4,0x6868282868686868,0x4043b3b060606060,0x201212161602020,0x201c1c080830304,0x69e1e1999858584,1118477]
def v2 := Packed.words pal 8 48 [0xb0b090904040101,0x3434080820201818,0x20202c2c7c7c1010,0x21e821e9d9d88080,0x73e073e050305030,0x4140c14167e167e0,0x4301430390039001,0x2087a08306830682,0x50510051006060f,0x220c0c0c0c0a200a,0x3901002c2cfcfc18,0x785858787a0a0870,0xe0e42420e0e3f3,0x888886868686808,0x51514144c144d111,0x70707879494a2a2,78371464103494,0x14942a922a929090,0x4052d2d2d2d2929,0x6a68080a62626260,0x12929290b0b4d4d4,0x69e029c029c16165,0x545414141413d3d3,0x58585a92928a8a8,5394955]
def v3 := Packed.words pal 8 48 [0x202535353530202,0x34aa34aaa8a80404,0x5d5d5d5d59595958,0x42c2c2c028e028e2,0x5350e0e2d2d0b0b5,0x41c6a6a16165a5a6,0x42569689c9d65643,0x52e2e16162dad84,0x345e5e32325d5d0a,0x70c0c01818bebe68,0x258988eced8584e0,0x43232060631b1848,0x43d3b3b6565080,0x41212baba64640a2,0x28297978d0d1696,0x606323204042e2e,0x90967670d0d6666,0x1010c6c61818c4c4,0x3031a5a42425a1a0,0x28835350686afaf8,0x6066b6b6b6b043d0,0x40c0c0c484848480,0x4941414949494941,0x36b6360303030312,7171437]
def v4 := Packed.words pal 8 48 [0x6e6e060605052626,0x5ede080822224c4c,0x39b84041c1c01011,0xb8840413939999b,0x7732773087208727,0xe810104e4ee6e64,0xa01819d5d5d5d5d,0x3b3b3b0303141414,0x529290529052976,0x540c0c8c8c0c0c0a,0x14acac1818a8a8a8,0x43c3c3bbb8303028,0x2101028280404787,0x256560a120a0c545,0x440404040a8a8444,0x163d04bc84bcbbbb,0xe0e052f052f2c7a,0x5c5c1e1e56565c5c,0x2829dddc38383838,0x5958505131315958,0x2026260a0a0a0a2,0x18f8f80202f6f64,0x31f9f83435f5f43,0x6c04006063fbf86,8487181]
def v5 := Packed.words pal 8 48 [0xc0c7d7d3c820510,0x1818fefe1a1afcfc,0x3436060430320200,0x1c1c1c182881e410,0x30b37372b2b0b0b8,0x1080808161656561,0xe82c2cdcdc2c2e1,0x3c2c2858593131d,0x604040b0b3a3a07,0x4c16170f0e08090d,0x3c3838a8a8d0d098,0x921207a08288078,0x525234342525313,0x54540a201c80000,0x787814403d04d0d,0x28812929a1a0c0c,0xf1d0e1c0e1c0e40,0x45123d103d101e3a,0x322c7e287e288a24,0x3030282839f4645c,0x62e048e048e048d0,0x31e1c5e1c5e1c5c1,0xe41cd81cd8263c2,0x302828306821c82,342790]
def v6 := Packed.words pal 8 48 [0x891089171907190,0xa181c1c0c141616,0x1c1c1cf818343838,0x78787a0870707200,0x60e050c0b0b060a0,0x11a08081c1c0c1a1,0x1003838390838381,0x4c7c79919494907,0x1232320808919109,0x1e12132322101125,0x500001224d224e3e,0x30080a34aa34aca4,0x501014b4b0101969,0x4032c98992f2e1a1,0x40808a660a660065,93917316115156172,0x1d9d25259c9c029b,0x8be0a60093ceeef,0x27c14ec11841430,0x4ac828600d003050,0x4047777080859595,0x404040404143420,74388869141276808,0x5251d19999830302,6857832]
def v7 := Packed.words pal 8 48 [0x525080870a570a5,0x36b6b6b68d4c8d4c,0x30b0242444ac4419,0x4d3b4d3963d02881,0x71f1f1f5aa85aa86,0x45612120a5412123,0x22c1cf8dcdc20201,0x4807a09954872046,0xabab050c2caa71,0x7018180c180c1901,0x107c7c14341434e0,0xf8f83028307020,0x30c0c1f1f2020202,0x60a1c70701a1a767,0x4418183c1838143,0x484848484040883,0xf412289073e0808,0xc4a0a680a4a0a18,0x18981428149818d0,0x7200298071783050,0x91060a098f053b0,0x7a0c141c5c0c141,0x4f86ab010f469541,0x57aed72ed72a5683,11579312]
def v8 := Packed.words pal 8 37 [0x32b106061e880606,0x4568c568c966c967,0x2c2c02d952d552d5,0x787dcdc0707015b8,0x7bb0fbb04ba04ba0,0x1220c0c1f781f781,0x4dc20209ef418182,0x1d04848886868685,0x11080832320e2e0b,0x1c0a1c0b220a1011,0x2fefefafa5e5c14,0x7804f82829090e06,0x102c101a001a0009,0xb5620200c0c058,0x409444284498160,0x80608868886881a,0x606c225c225100c,0xf8c418a418b8986,853864237965083]
def bank := toC16 ((((v0 ++ v1) ++ (v2 ++ v3)) ++ ((v4 ++ v5) ++ (v6 ++ v7))) ++ v8)
def st := Packed.states inputs bank 9
def hh := Packed.hints code
def d4_0 := st 1 [109701516514]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p4_0 : LevelN true tar 4 d4_0 := levelStep_fast (nl := 0) (nx := toC16 []) (hh 0 219 []) cfg (LevelN_nil true tar 3) (by decide +kernel) rfl (by decide +kernel)
def d4 := d4_0
theorem p4 : LevelN true tar 4 d4 := p4_0
def d5_0 := st 10 [0x110473006cb84d60,0x486939b30063484d,0x1b30690384d2208e,0x5cc55caa33d5c267,0x2271258023a4891c,0x44e2413580239abf,0x8e922469490237e,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p5_0 : LevelN true tar 5 d5_0 := levelStep_fast (nl := 1) (nx := toC16 d4) (hh 4 219 [69956680285824]) cfg p4 (by decide +kernel) rfl (by decide +kernel)
def d5 := d5_0
theorem p5 : LevelN true tar 5 d5 := p5_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g6 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 10) (nx := toC16 d5) hs cfg p5 (by decide +kernel) rfl
def d6_0 := st 12 [0x5922e54b922e50b9,0x140c674a32c45031,0x48448a0634a50112,0x6135902245031c90,0xce13588220633e5,0x19f3213588239803,0x319cd2134982206,0x1e1339c239aa79ce,141]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_0 : LevelN true tar 6 d6_0 := g6 (hh 4 219 [7401963136]) (by decide +kernel)
def d6_1 := st 12 [0x4f34a4c11a7c48ec,0x234f3484d2608e6a,0x1a4c11cd540d2930,0x6cb84d2508d40d21,0x611cc01826918440,0x19c0e13588235523,0x33e640e135882398,0x2e339a40e1349822,424633]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_1 : LevelN true tar 6 d6_1 := g6 (hh 8 221 [0x713006f4c001b930,3073]) (by decide +kernel)
def d6_2 := st 12 [0x57099ce11cd55ce7,0x4a11cd4480e92846,0x155cec08c480e134,0x608e6aae69498231,0x40eb2046ae6909a4,0x1c26b2047351234,0x4201c26738462469,0x2691847300709a47,37326904]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_2 : LevelN true tar 6 d6_2 := g6 (hh 5 225 [0x301803c4c0600f13,890]) (by decide +kernel)
def d6_3 := st 12 [0x5f3495c11aec48ec,0x38cf0527b365d2b6,0x134c14ce0899e0a6,0x4d257046e1123b02,0x349d9722e9a4ecb8,0x650897738729b4ba,37343977]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_3 : LevelN true tar 6 d6_3 := g6 (hh 0 225 []) (by decide +kernel)
def d6_4 := st 12 [0x1f2e9ca112ee78e5,0xe0e36e68d283047,0x61a420675dc239a3,0x410414239abe18d0,0x2312be9d811cd44,0x91a420a25f4de57,0x1a34840de8304735,9786689127447]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_4 : LevelN true tar 6 d6_4 := g6 (hh 2 225 [473]) (by decide +kernel)
def d6_5 := st 12 [0x12d099a11d0448e5,0x4a11cd44aa092846,0x74492508c4aa0134,0x1bf4482692847357,0x52508e6a25584942,0x44afe92846255809,0x8c4afe13494239a,0x254d3b0db12a51d8,876]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_5 : LevelN true tar 6 d6_5 := g6 (hh 1 225 [0]) (by decide +kernel)
def d6_6 := st 12 [0x12099ca6dcd448e5,0x4ce708e6b06739b6,0x344e246f3a823830,0x413498239a89c492,0x7357f34a4c1189c4,0x4a0237f3484d2608,0x12bfa5011bf44e24,0x6d89c48ec08c4e]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_6 : LevelN true tar 6 d6_6 := g6 (hh 4 226 [16128]) (by decide +kernel)
def d6_7 := st 12 [0x12379d113891bcec,0x492489c4b447644e,0x1c48269204735138,0x48b0462581430231,0x625873b22c6d891d,0x43023a0891a52408,0x5034ac81189684d2,0x206909ac811cd44a,71829]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_7 : LevelN true tar 6 d6_7 := g6 (hh 11 228 [0x7071cff81858fff]) (by decide +kernel)
def d6_8 := st 12 [0x32047357e891a564,0x30b2046fd123484d,0x6026b2047351234d,0x15fcd2b20462469a,0x2bf9a426b2047351,0x6dcd448d2920462,0x1bcea36c48d21349,0x73aa27882ba2714,0x239a34e0d2608c53,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_8 : LevelN true tar 6 d6_8 := g6 (hh 2 229 [29833240]) (by decide +kernel)
def d6_9 := st 8 [0x693982269c184d26,0x59883484ce6cd620,0x229e43892b7466f2,0x71456e282653e6b1,144]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p6_9 : LevelN true tar 6 d6_9 := g6 (hh 4 229 [129497]) (by decide +kernel)
def d6 := ((((d6_0 ++ d6_1) ++ (d6_2 ++ d6_3)) ++ ((d6_4 ++ d6_5) ++ (d6_6 ++ d6_7))) ++ (d6_8 ++ d6_9))
theorem p6 : LevelN true tar 6 d6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append p6_0 p6_1) (LevelN_append p6_2 p6_3)) (LevelN_append (LevelN_append p6_4 p6_5) (LevelN_append p6_6 p6_7))) (LevelN_append p6_8 p6_9))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g7 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 116) (nx := toC16 d6) hs cfg p6 (by decide +kernel) rfl
def d7_0 := st 12 [0x679a0de110a04ce7,0x3e6a5827c2215099,0x47c8d0384f8466c5,0x4020609a4e450081,0xc81ced6d004af08,0x3d088040e1349c22,274633]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_0 : LevelN true tar 7 d7_0 := g7 (hh 27 219 [0x7ac2cebffe375fff,16324944291]) (by decide +kernel)
def d7_1 := st 12 [0x1104864ed23864bd,0x642673844326b3b4,0x257ce07f9b8fe110,0x4e8bd2c4e49f08a1,0x6d4515e119d95e5d,308199559996]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_1 : LevelN true tar 7 d7_1 := g7 (hh 11 219 [503196479]) (by decide +kernel)
def d7_2 := st 12 [0x110e9aced08cf0af,0x1c26938443a1339c,0x14815f3d1fc22020,0x5266b2bc233e2bc2,0x19140c7c8467e57,0xa00fe2f1317a]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_2 : LevelN true tar 7 d7_2 := g7 (hh 9 219 [131547438333]) (by decide +kernel)
def d7_3 := st 12 [0x7508a70af4e020bd,0x108a063e40c29041,0x6149ce1113018ed0,0x4229d2be823f8440,0x881c52738453c57,4873129559146870]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_3 : LevelN true tar 7 d7_3 := g7 (hh 12 219 [0x3303ccd73ffbfbf9,3766065182]) (by decide +kernel)
def d7_4 := st 12 [0x115295e11131aced,0x3e84112bc22a72bc,0x257d0c2257aa4d65,0x514af549b8afa204,0x115715f460895e11,36377276]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_4 : LevelN true tar 7 d7_4 := g7 (hh 26 219 [0x375fd7af5606ef67,980320]) (by decide +kernel)
def d7_5 := st 12 [0x4517018f91a2e89f,0x18ad088b80c1349c,0x60440c6703a58da0,0x61349422063481d2,0x4642f041ea110301,0x7a8c9764f8bcba5e,0x5e45031f22fa3820,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_5 : LevelN true tar 7 d7_5 := g7 (hh 9 219 [715121967]) (by decide +kernel)
def d7_6 := st 12 [0x5d17bdcbd84018bd,0x4412064346443031,0x239c225d031da320,0x40661820fc088198,0xf80c7c8440cc33b,0x480317ae1031720e,478175990]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_6 : LevelN true tar 7 d7_6 := g7 (hh 8 219 [68584389542]) (by decide +kernel)
def d7_7 := st 12 [0x63041f80e21818dd,0x24f9229100c7c818,0x49140d4a3e48a06a,0x2eb0317a0b22818f,0x1a8e7c8448a063b,0x4b3e5d445031f245,0x4503530f92281a]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_7 : LevelN true tar 7 d7_7 := g7 (hh 8 219 [68182636381]) (by decide +kernel)
def d7_8 := st 12 [0x45a71724503534f9,0x140c74bac8a063e4,0x6044120633a58112,0x4724342209031a52,0x1ce5d6317a110481,0x7731cc65f0440c5f,0xc73217c110318c]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_8 : LevelN true tar 7 d7_8 := g7 (hh 33 222 [0x13265fe00dd2ab95,0xc706f4f87f7f7f,30412061283306]) (by decide +kernel)
def d7_9 := st 12 [0x4f2bc22063384d26,0x4d270881a2476846,0xd3cd2770440c690,0x4694b02350349dc1,0xc69649dc110344,0x31a4de771a59257,0xc768440c6909a4c,71944]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_9 : LevelN true tar 7 d7_9 := g7 (hh 58 225 [0x1af3ea1bf0050000,0x6c4ed4039a60d898,0x1803fbd00ea103c0,0x6d4c1b33eafc1cf,0x73074cd1b75efffa,64887306491962]) (by decide +kernel)
def d7_10 := st 12 [0x19031da06649aced,0x2d25031bcd676846,0x351c26938440c133,0x70881a941349c220,0x26838440c6709a4,0x18267241c227003,0x6911db510895e11,0x918440c75844]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_10 : LevelN true tar 7 d7_10 := g7 (hh 13 236 [0x45f03d6a003fbc5]) (by decide +kernel)
def d7_11 := st 12 [0x5a1a95e1194018ed,0x1caf088d40e1349d,0x39dc372e97b520,0x4af089940e76845b,0x2a15e3a6d15edaa9,0xaa8bf551fc0f]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_11 : LevelN true tar 7 d7_11 := g7 (hh 7 238 [272601535]) (by decide +kernel)
def d7_12 := st 12 [0x560395e3a088e4cf,0x440edb39db54a2be,0x42e93a3a32040de0,0xe73844ba073b47,0x374223c1d99e116e,0xe2c01cdb070f0ba,94505018232]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_12 : LevelN true tar 7 d7_12 := g7 (hh 11 239 [0x74ffbf99fce41dd3,7694]) (by decide +kernel)
def d7_13 := st 12 [0x110397ce78281cbb,0xc0e7e044c40739c,0x73f02263039dc653,0x4119081ced329900,0x37cce5737cce073b,0x572bc22670384d26,18975389766]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_13 : LevelN true tar 7 d7_13 := g7 (hh 24 239 [0x5000efebffea95,32]) (by decide +kernel)
def d7_14 := st 12 [0x709a4e118901ced,0x5c11ab9a4ee089a4,0x11a40e96044d3583,0x6931a4de073b8231,0x40e1349c22690384,0x46b20709a4e11a9,0x1349c2207a504d27,0x600709a0e113381c,137]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_14 : LevelN true tar 7 d7_14 := g7 (hh 24 245 [0x1740f6983d260037,0x707bcc010794c3,7164485303527018,13032]) (by decide +kernel)
def d7_15 := st 12 [0x112bc2207099c907,0x440e75846b657d68,0x52bc2207921d7230,0x4ba4eb92b85eb829,0x22974f922ba4bb21,0xa5d3b5d65d2f416,137]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_15 : LevelN true tar 7 d7_15 := g7 (hh 20 255 [0x72ebbbffdfcbd5fd,622]) (by decide +kernel)
def d7_16 := st 12 [0x112299cee22938b9,0x14e4678448a693b8,0x63b82267231dc112,0xed08d74af089a48,0x46ba693b8220989,0x702b82209891a52c,5060778488229]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_16 : LevelN true tar 7 d7_16 := g7 (hh 41 255 [0x413ef018e0de9aae,0xff9f5050dfaf783,61775986682620]) (by decide +kernel)
def d7_17 := st 12 [0x6d08d7caf08d78af,0x4496673982209909,0x2598e11259a4e60,0x6c25ed802257844e,0x2ed88bd36974bd2e,47555118045374]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_17 : LevelN true tar 7 d7_17 := g7 (hh 29 257 [0x6b67afe767f42013,0xeabd7ff71b83]) (by decide +kernel)
def d7_18 := st 12 [0x3d2c1749d2b18c9e,0x293a5d8293b642e9,0x36627ecb0527cbd0,0x5a20a4fc16ce4fc1,0x1f82da89fb4c149f,1488937]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_18 : LevelN true tar 7 d7_18 := g7 (hh 13 258 [0x97205afaefefe5]) (by decide +kernel)
def d7_19 := st 12 [0x1f82d309f82db09f,0x691e118291e11829,0x6070441a6743a0b6,0x6dc5d838220d34a1,0x6c48edb7c14bb82,0x24694b023702bc22,69740]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_19 : LevelN true tar 7 d7_19 := g7 (hh 21 258 [0x5d07b95d5c900240,492576417]) (by decide +kernel)
def d7_20 := st 12 [0x698315c11b81a4ee,0x364276834d26f3b8,0x53197d710895e110,0x4d277044ba673b8b,0x33c225d359da112e,0xe6d174ed089c0ba,195441392]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_20 : LevelN true tar 7 d7_20 := g7 (hh 32 262 [0xf02bfabdef420b3,0x3ffdfee9b8dfafc]) (by decide +kernel)
def d7_21 := st 12 [0x2d2eb60bc2eba4bd,0x197b722e97ada2e9,0x2673b2e85d2f4bb7,0x1da112e9a4ec0897,0x8976ea76dc8225d,0x3a6e3b4da112e9da,137]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_21 : LevelN true tar 7 d7_21 := g7 (hh 39 263 [0x8b74dc6fefe5dff,0x7d3071820f32b70e,0x5fff071b063fb80d,521985]) (by decide +kernel)
def d7_22 := st 12 [0x672f9cc1138174cd,0x34d277428ce57044,0x12bc22692f9cc0e3,0x422579b61457dd82,0x3c15e113817cc7bb,0x5277044c2673b823,70409]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_22 : LevelN true tar 7 d7_22 := g7 (hh 41 269 [0x63febd7f579d93b7,0xcf57afe767740e0,7582223]) (by decide +kernel)
def d7_23 := st 12 [0x62349cc113119ce6,0x120a4f98e0a4f044,0x186040cf324149e3,0x50e0899c200f4382,0x430d257044d21007,0x6e861acaf08de4af,229019769]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_23 : LevelN true tar 7 d7_23 := g7 (hh 41 271 [0x56045086cf5fc6cf,0x5c21f3dd20f6e8ae,0x3fbff5e10f9fea8d,1588666]) (by decide +kernel)
def d7_24 := st 12 [0x6531c34fc08de8af,0x3c237c2b8237b2b8,0x608c482076846fa5,0x237d2b8237d349d,0x379dc11891a42096,0x6c08c8420769a420,36836153]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_24 : LevelN true tar 7 d7_24 := g7 (hh 35 272 [0x406e3641acf57bd,0x1139870894cec82a,3988811292]) (by decide +kernel)
def d7_25 := st 12 [0x7241822703384d06,0x4611339dc113384c,0xdf8af0899e48774,0x312099cf123795e1,0x448ed08c4aa07684,0x7684625583b4237e,0x2312c01da11895fc,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_25 : LevelN true tar 7 d7_25 := g7 (hh 56 279 [0x55fbdef7959eaf55,0x60f6983626da8b50,0xdc01e001fab80d,32175480022384]) (by decide +kernel)
def d7_26 := st 12 [0x6d8915a1189604ed,0x462413396246f2b4,0x18984ce708e08af0,0x6281339c23832bc2,0x379d86d3484ce708,0x118a9a42692454d2,18831451064]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_26 : LevelN true tar 7 d7_26 := g7 (hh 85 289 [0x127e0b0a502c2a57,0x362dc6eaffa82dc0,0x482611e9b0c046a,0x401ff84927ffe37,0x7f182493fc24d3b5,0x5ebdeabfafeaeabf,10]) (by decide +kernel)
def d7_27 := st 12 [0x7e349dd1608c48ee,0x3cee08dfcd277046,0xc48d21349a24693,0x3123b02313891d81,0x2312a81a52c8b04,0x2c25811bf448d296,0x12bf9a52c08c48d3,4936120234762310]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_27 : LevelN true tar 7 d7_27 := g7 (hh 77 298 [0x4253345f9401def5,0x6e60da984ae60eb9,0x18ff8700ffa90007,0x70fc14870093fe12,0x26001fab8039e6f6,0x1f50003de601d096,0xea07fcc03a825b]) (by decide +kernel)
def d7_28 := st 12 [0x693b02312c09a52c,0x4912349bcec36c48,0x1c50ee08c48d2134,0x27704704693b8231,0x22669379dc6d899a,0x3484d26899a4de75,0x6e8b046287704626,36084761]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_28 : LevelN true tar 7 d7_28 := g7 (hh 85 321 [0x29616246142693ea,0x7ea2b70093f586ba,0x66b36e1309a8c757,0x9e4c27530b7099,0x7a7fe142985027a3,0x463b9ebf0918e87c,0x1317efff7fffaeba,0x1cc2533fd7aeb84c,2088467]) (by decide +kernel)
def d7_29 := st 12 [0x4349dc6d8a1a4ee,0x3cea8a1a4de77453,0xc50d21349a28693,0x2693b82385349dc1,0x1dc11c31a4ee8b1b,0x73620d257044d387,0x2321349d86d3484c,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_29 : LevelN true tar 7 d7_29 := g7 (hh 74 328 [0x58fd74b1df9ebf58,0x183ae7ff5ffaebfe,0x26f5dd35d77f428f,0x135854a9428b309b,0x6164017ef2aac051,0x55ffeaf429330a14,23467]) (by decide +kernel)
def d7_30 := st 12 [0x69379dd20349bcec,0x4ce6909a4de76484,0x9c0d213418d26f0,0x277044d2133920c1,0x2269921dd23089a,0x8c602673460de57,0x321339c2319909da,140]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_30 : LevelN true tar 7 d7_30 := g7 (hh 81 330 [0x57ebf8282dd555ff,0x42cfffaddbababfe,0x7ef7abfabf959ebf,8297667805151061]) (by decide +kernel)
def d7_31 := st 12 [0x93795e118d04ce7,0x4cd673c84de6b3b7,0x3099ce6f8d95e6f0,0x4d81339f14378463,0x3795c118e04ce636,0x14678463a1339a3a,1175693]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_31 : LevelN true tar 7 d7_31 := g7 (hh 24 331 [0x4d980059ef0a5cc1,0x17959fc6cfe7642]) (by decide +kernel)
def d7_32 := st 12 [0x21379b8edc51bcaf,0x426739bc266e39e,0x43b42321c59da119,0x6119084ce508c871,0x48c238e39c238d2b,0x2d08e40af08e3caf,72841]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_32 : LevelN true tar 7 d7_32 := g7 (hh 13 334 [0x2dc6fc29b3e6300a,154514]) (by decide +kernel)
def d7_33 := st 2 [0xc9cc8bdc94c8bd]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p7_33 : LevelN true tar 7 d7_33 := g7 (hh 0 335 []) (by decide +kernel)
def d7 := ((((((d7_0 ++ d7_1) ++ (d7_2 ++ d7_3)) ++ ((d7_4 ++ d7_5) ++ (d7_6 ++ d7_7))) ++ (((d7_8 ++ d7_9) ++ (d7_10 ++ d7_11)) ++ ((d7_12 ++ d7_13) ++ (d7_14 ++ d7_15)))) ++ ((((d7_16 ++ d7_17) ++ (d7_18 ++ d7_19)) ++ ((d7_20 ++ d7_21) ++ (d7_22 ++ d7_23))) ++ (((d7_24 ++ d7_25) ++ (d7_26 ++ d7_27)) ++ ((d7_28 ++ d7_29) ++ (d7_30 ++ d7_31))))) ++ (d7_32 ++ d7_33))
set_option maxRecDepth 18000 in
theorem p7 : LevelN true tar 7 d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p7_0 p7_1) (LevelN_append p7_2 p7_3)) (LevelN_append (LevelN_append p7_4 p7_5) (LevelN_append p7_6 p7_7))) (LevelN_append (LevelN_append (LevelN_append p7_8 p7_9) (LevelN_append p7_10 p7_11)) (LevelN_append (LevelN_append p7_12 p7_13) (LevelN_append p7_14 p7_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p7_16 p7_17) (LevelN_append p7_18 p7_19)) (LevelN_append (LevelN_append p7_20 p7_21) (LevelN_append p7_22 p7_23))) (LevelN_append (LevelN_append (LevelN_append p7_24 p7_25) (LevelN_append p7_26 p7_27)) (LevelN_append (LevelN_append p7_28 p7_29) (LevelN_append p7_30 p7_31))))) (LevelN_append p7_32 p7_33))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g8 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 398) (nx := toC16 d7) hs cfg p7 (by decide +kernel) rfl
def d8_0 := st 6 [0x3f07050bf05850bf,0x850af3d0fe14081,302651361]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_0 : LevelN true tar 8 d8_0 := g8 (hh 72 219 [0x18f5f47f9e47758c,0x51feb1acf60598f6,0x2ffd197cf9f0df71,0x96001b2723fbd7f]) (by decide +kernel)
def d8_1 := st 6 [0x78379ec7f0a04cbf,0x78482a5f8442a579,689355]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_1 : LevelN true tar 8 d8_1 := g8 (hh 132 220 [0x3d630ecf51bfa3bd,0xa30b458aa355496,0x1634b22cc6238c59,0x18f8cecbe552b1a6,0xcf8637ddf0faf86,0x50ef952fbf5ffbe5,0x2cea007c9c8f9f3f,487354065182530]) (by decide +kernel)
def d8_2 := st 6 [0x7e7f1fcfc3f9f47f,0x22fc9e002fc16802,10]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_2 : LevelN true tar 8 d8_2 := g8 (hh 101 222 [0x7ea9ffaf5776d1b7,0x5c44fbf443fabfa3,0x7eeff7f7afebff72,0x5ebfaf1b37def77f,0x5f3df77be561ffbf,8062]) (by decide +kernel)
def d8_3 := st 6 [0x1f2c000bf2b0009f,0x1de5b0017e58001,409019911258528]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_3 : LevelN true tar 8 d8_3 := g8 (hh 103 222 [0x5ef7f7afebe79e75,0x6c47dd96bdf3fff3,0x31916301b52b45fc,0x724be01b6739b124,0x6eeeefeefffdf77b,549684226781]) (by decide +kernel)
def d8_4 := st 6 [0x6f33000bf40840bf,0x1c22822bc2200081,519789969670759]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_4 : LevelN true tar 8 d8_4 := g8 (hh 96 223 [0x1befd7cc25ebe447,0x3fff1b859eafc0db,0x7effd79fb8752ffc,0x46ea56ef7ffd5d5d,0x77bfbd783767ffa3,0x1f7ff1188fffafdd,57]) (by decide +kernel)
def d8_5 := st 6 [0x7d008d0bf17804bf,0x412063f40206041,0x60d17e0b00818fb0,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_5 : LevelN true tar 8 d8_5 := g8 (hh 30 224 [0x2f9ebefd5f39bbe,0x1def5f340fbbe77]) (by decide +kernel)
def d8_6 := st 6 [0x6f03070bf0d818bf,0x4802063fc2201031,0x11c17e010304cff0,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_6 : LevelN true tar 8 d8_6 := g8 (hh 36 226 [0x704ff19d1efbbdfd,0xd0fbef0d0340d00,0x7de060681a000fb3,1523322]) (by decide +kernel)
def d8_7 := st 6 [0x7b0c81cbd008e4bf,0x7c0e1a2fc1601039,31028446413029]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_7 : LevelN true tar 8 d8_7 := g8 (hh 51 227 [0x7b927f17707cf5f7,0x6eef400b4748e924,0x689a06eeef7f7bd7,4932]) (by decide +kernel)
def d8_8 := st 6 [73077807953485039,0xc7f0081c267f848,0x64105ea107f4]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_8 : LevelN true tar 8 d8_8 := g8 (hh 64 229 [0x74e68540f2ba36f7,0x3d603967344d0007,0x33172a33e2cc5836,0x73b9e91cefee5fef,0x73c7d1ff93ae5c0]) (by decide +kernel)
def d8_9 := st 6 [0x3f05864bf04864bd,0x495e190817e0e0c9,155041382945]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_9 : LevelN true tar 8 d8_9 := g8 (hh 87 231 [0x4e073a7f177f773f,0x7dce915dcf048ee7,0x6ffbc71ce62fa473,0x5ebfaf46de57e333,0x1cf1f473d03dcf3f,0x45203e8939e0744c,142]) (by decide +kernel)
def d8_10 := st 6 [0x3f008f8bf0c84cbf,0x97e430097e01201,79543912608]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_10 : LevelN true tar 8 d8_10 := g8 (hh 44 235 [0x76677ee0754e3bbd,0x741cd37dd703d19e,0x372e99c0e19f721d,2036]) (by decide +kernel)
def d8_11 := st 6 [0x127791c025fa147f,0x30fe012497e11008,19339240]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_11 : LevelN true tar 8 d8_11 := g8 (hh 66 237 [0x3d7f5e8cfa5af7f2,0x20e79d9e0739ce7f,0x4e41d13076cdef52,0x5d567f5b3faaf6fb,7867]) (by decide +kernel)
def d8_12 := st 6 [0x3f27804bf05868b7,0x97e560093e01291,755933629184]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_12 : LevelN true tar 8 d8_12 := g8 (hh 98 238 [0x1badf0b3deb6ab15,0x4fff9fcb5bb7afba,0x7beffbfbd7f5fe3d,0x64630d84b46e2df7,0x201967162118b73]) (by decide +kernel)
def d8_13 := st 6 [0x1100834ef2d804bf,0x7c025d2f4025d2fc,5267232359268]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_13 : LevelN true tar 8 d8_13 := g8 (hh 49 239 [0x6e7cf777770dd6db,0x7183f77ffbbf726f,0x1ebbb946dd7cff6]) (by decide +kernel)
def d8_14 := st 6 [0x6f080709f33004bf,0x516e871fc2201081,2283782753]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_14 : LevelN true tar 8 d8_14 := g8 (hh 75 240 [0x1f1f445db2496f52,0x29a200d53bbfc0d5,0x59db6f77bdda200d,0x48d551d9ef5ebc0c,0x67bd5ef57bcecdad,58]) (by decide +kernel)
def d8_15 := st 6 [0x6f08804d677a247f,0x44026e3bcda11009,0x10084ce708a28af0,2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_15 : LevelN true tar 8 d8_15 := g8 (hh 127 240 [0x3fbd7f5f1ce7fe5d,0x335101eef7bbfdce,0x3bc87de58cf483a6,0x1b8c7e0eb036f79d,0x17f341e31b77abfe,0x3fbff5ff2ebbbdf8,0x3d7efebf05bbd1b7,0x73072cc0ef38181b,0x27f5fc67a0ea981d,4157438]) (by decide +kernel)
def d8_16 := st 6 [0x7f009d8bf009d0bf,0x7874105ea307f458,362315]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_16 : LevelN true tar 8 d8_16 := g8 (hh 82 244 [0x2f59657d27dd73d2,0x172a33e2cc590ecc,0x44927ffdcb55cf66,0x6873bff27739738e,0x68ae89d17d00c099,17]) (by decide +kernel)
def d8_17 := st 6 [0x2f0e840bf07074bf,0x197e120e97e110e9,257818608545]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_17 : LevelN true tar 8 d8_17 := g8 (hh 79 244 [0x23e8e631cfa4eba7,0x7f5fbca46fdfc6c7,0x5031c51140ff7f7a,0x40d517d1aa0fc7e8,0x53bd06ace2905f44,0xebfa0f59835a6f]) (by decide +kernel)
def d8_18 := st 6 [0x1c3f87c0e5fa347f,0x73ec40072fd1e3fa,360576]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_18 : LevelN true tar 8 d8_18 := g8 (hh 69 246 [0x1767ecf967bd57af,0x1fdebfaf894fc677,0x75fb3deaf7ddfee7,61935]) (by decide +kernel)
def d8_19 := st 6 [0x2039fe110101cef,0x8bf0101c267f848,0x23808bf480fe430]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_19 : LevelN true tar 8 d8_19 := g8 (hh 45 246 [0x6de083da6007f9be,0x7c4a39cf6f977bee,667848120593402]) (by decide +kernel)
def d8_20 := st 6 [0x3f488fe1104808ef,0x117a022917e4f011,1254402018208]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_20 : LevelN true tar 8 d8_20 := g8 (hh 49 249 [0x77859efdeef07c4d,0x7fbee377ddb7dfd9,0x56eeffba2ddddddd,5780000]) (by decide +kernel)
def d8_21 := st 6 [0x1101040ef33008bf,0x44046b3bc22932bc,0x2099ce6d08808ef0,1088]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_21 : LevelN true tar 8 d8_21 := g8 (hh 103 249 [0x5f82027bdc696bed,0x5e0bff1fff8dff7a,0x7f9fb877f7febf7b,0x7a9a0f49b37bf41f,0x2dbbd9f796065601,0x6ffbfbd78dc1eb35,0x3da60a59da8fffaf,2087552]) (by decide +kernel)
def d8_22 := st 6 [0x7d1780cb7011d8bf,0x7c48062fc0609031,0x900e5f8184a5]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_22 : LevelN true tar 8 d8_22 := g8 (hh 35 252 [0x7f60756958566306,2472549841886]) (by decide +kernel)
def d8_23 := st 6 [0xa5fa507f03894bf,0x7a547f0488cbf019,9606]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_23 : LevelN true tar 8 d8_23 := g8 (hh 97 253 [0x3f275660d9eb1ef,0x45927f1ca3446577,0x5e937a48fef5fd7c,0x188e31645185a2c9,0x154ac198b0659166,30303]) (by decide +kernel)
def d8_24 := st 6 [0x3a5f840465fa5c7f,0x70909f01974bd019,53548768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_24 : LevelN true tar 8 d8_24 := g8 (hh 86 253 [0x11fdebfaf51b4f3c,0x3868c7c66f4748e9,0x6e1bf71db8dfb865,0x3ff5fff5f176dc6f,467525446901]) (by decide +kernel)
def d8_25 := st 6 [0x323fa607f080949f,0x41797e9b1fd343fa,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_25 : LevelN true tar 8 d8_25 := g8 (hh 88 253 [0x7bd5ef55ea8faac5,0x5e567ae1b74b3e2c,0xb955c975fdebff7,0x4f0b3d4920b2e7b3,4094747501]) (by decide +kernel)
def d8_26 := st 6 [0x107ea707f020d09f,0x740809031fa04030,9082019590537413]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_26 : LevelN true tar 8 d8_26 := g8 (hh 112 255 [0x24916450b427d0a4,0x57c9d8b244bc90a1,0x33bc09002d1fdebf,0x5fc1c3303fe6ee36,0x6724f727ffdfdfcf,0x11d2386d3f92407e,0x3f82013fcfc5f8d0,7016372785501]) (by decide +kernel)
def d8_27 := st 6 [0x7f020e0bf030a4bf,0x20440e77a787f4e8,118790112]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_27 : LevelN true tar 8 d8_27 := g8 (hh 86 261 [0x46e83c1019be3bbd,0x7bd7f5e36897901e,0x6f918c919e490247,0x7fc1e1bc07f7afeb,0x77bd0cd344d01079,3096]) (by decide +kernel)
def d8_28 := st 6 [0x105ea7c7f020f8bf,0x4820b714020bf130,69375970]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_28 : LevelN true tar 8 d8_28 := g8 (hh 89 265 [0x4c5ca8cf737eefc6,0x22493fb97f85972d,0xddffe4ee72efdc7,0x455eb6a09c9b9733,0x53e32a1019a31d9,75109304908676]) (by decide +kernel)
def d8_29 := st 6 [0x423fa807f048a0bf,0x7898205f82c4c5fa,559498]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_29 : LevelN true tar 8 d8_29 := g8 (hh 106 266 [0x4bbbb81099b95f45,0x5ebfaf923db1b4ef,0x73d98b12cceb203f,0x6bc71d1cc5f48e8a,0x7821533f7e377af,0x1e8ae9fdebfaf3f6,25780508814062]) (by decide +kernel)
def d8_30 := st 6 [0x3f058a0bf02138bf,0x7a8c7f510fe0b511,136713]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_30 : LevelN true tar 8 d8_30 := g8 (hh 99 268 [0x7923d17c55cf5dc6,0x7b922e5cb0b0bc65,0x329757f7afbb7a16,0x48b2481662d9e164,0x1b96169d8c591f14,812070]) (by decide +kernel)
def d8_31 := st 6 [0x4a5f8a4185ba907f,0x72bd4c3fa947f021,1092]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_31 : LevelN true tar 8 d8_31 := g8 (hh 142 268 [0x4fd885a2a53c5924,0x357ce4cebe5bdffc,0x75d38cab0acf55eb,0x7bd7f5f23e49d8b9,0x3b3d63157a8d0247,0x64d3f0fdebf47c7,0x5dc9fbfbd7f5ffa1]) (by decide +kernel)
def d8_32 := st 6 [0x50a32fd503fa9c7f,0x2044d67784450578,36189019616]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_32 : LevelN true tar 8 d8_32 := g8 (hh 121 269 [0x11fdebfaf7c9278c,0xbe059eb204748e9,0x38c717c7a75527b3,0x7f84366b83c3dd09,0x7fee81ee87f7afeb,0x1ec1bddc9fd8f740,0x1c65841cc842e630,3999605]) (by decide +kernel)
def d8_33 := st 6 [0x111494e04089b8ef,0x58feaa1fc22a92bc,5640170]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_33 : LevelN true tar 8 d8_33 := g8 (hh 157 273 [0x7bd41dd03d2eb037,0x751dab6daa37bc2c,0x41e7f47d6bf7e3e3,0x63059fdebd2ce0c2,0x7a8fffd5eafd78d,0x894ff3f07087cfa,0x6b3f7f46dc7dedfe,0x3faf5927f2acc1b3,0x6cc58767ac833fbd,3]) (by decide +kernel)
def d8_34 := st 6 [0x54578a8105eab47f,0x78ac105fab87f088,363211]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_34 : LevelN true tar 8 d8_34 := g8 (hh 80 277 [0xacf5bbb3172a33d,0x4d919195e8dacb97,0x7afebd46d3cf26cf,0x5d119811d23a48fe,240738]) (by decide +kernel)
def d8_35 := st 6 [0x7f15830bb058acbb,0x78445657ac07f578,11335]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_35 : LevelN true tar 8 d8_35 := g8 (hh 108 278 [0x491d9ebdecdb159d,0x1663e6cf55ea30d,0x71f1feb162b6967b,0x3faf4b23211598c6,0x5f22c93f84523fbd,0x20480759c7f7afe]) (by decide +kernel)
def d8_36 := st 6 [0x585782c585dac87f,0x681cbf16818bf088,5869538]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_36 : LevelN true tar 8 d8_36 := g8 (hh 96 279 [0x6abe6cf58c1b3d46,0x7508b4d461fe35b3,0xd92218dfbfbd7f5,0x34633cf3afebc8a4,0xcfef5fd7ac90690,4]) (by decide +kernel)
def d8_37 := st 6 [0x602820fd190149f,0x3d683f8440c053bc,796592022044903]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_37 : LevelN true tar 8 d8_37 := g8 (hh 59 279 [0x71919ee1a2de79ff,0x7f7afebe458b27f1,0x58167a3230cc1868,6503]) (by decide +kernel)
def d8_38 := st 6 [0xa5f9580a4fad87f,0xadcaf2e814bd2e8,790042593]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_38 : LevelN true tar 8 d8_38 := g8 (hh 84 279 [0x6ac55b6b3d81663d,0x46ee4657b598c0b3,0x56eee37771bff3bb,0xb3de167aabbfff2,0x757ce6ef8ec8df]) (by decide +kernel)
def d8_39 := st 6 [0x2e03020fd170d0bf,0x19705f8b812063f4,0x32e8bf5c818bf0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_39 : LevelN true tar 8 d8_39 := g8 (hh 35 279 [0x3de8719dc17cf5f7,0x5e7f8ce8f7ddefef,8]) (by decide +kernel)
def d8_40 := st 6 [0x2e031fe1117018ef,0x18bd17018267f848,0x61c97a061c17a370,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_40 : LevelN true tar 8 d8_40 := g8 (hh 54 281 [0x3452180040cc6e7e,0x75b9d3fa488bd1c7,0x70422f2ff39ca91c,0x539dfc99ceb739c,136898618268]) (by decide +kernel)
def d8_41 := st 6 [0x110301ced1e018bd,0x1c267e8480c073f4,0x6041ea321797e060,3008]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_41 : LevelN true tar 8 d8_41 := g8 (hh 63 283 [0x54a9fce924fe3b45,0x7f7f2948bc8bca55,0x63a39045e914a00,0x6739ee6e0e60e1c3,0x3823d3cce5073a39]) (by decide +kernel)
def d8_42 := st 6 [0x9031fa2f030e0fd,0x700c5faec0c5f8bc,0x32f8bf032f4bf5]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_42 : LevelN true tar 8 d8_42 := g8 (hh 33 290 [0x4df99700047e7266,0x3a3df1c5333a2120,37469839]) (by decide +kernel)
def d8_43 := st 6 [0x5f070bcbf17afcbf,0x68c8685fb045f600,839057935]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_43 : LevelN true tar 8 d8_43 := g8 (hh 125 292 [0x72732a11f9aa3301,0x7debfaff3ceb1ee6,0x5b57f7afebe2cc63,0x111462905a2c3b36,0x458c24964598c8b1,0x7dfd271baa9290d9,30940202852595]) (by decide +kernel)
def d8_44 := st 6 [0x9031ba3204818fd,0x18bd191740c7e8c8,0x22fc6411031de5d0,408]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_44 : LevelN true tar 8 d8_44 := g8 (hh 75 294 [0x73bf9ce77b89bfbf,0xddd1c9bfbb93048,0x137ee08fcfb9ce77,0x230e72673bfbf777,0x134de7e4c11ce538,0x5de866041cd42fc1,155515683]) (by decide +kernel)
def d8_45 := st 6 [0x66197c06618d0fe,0x140c5f81988343f8,0x61a1ba061a020fd6,576]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_45 : LevelN true tar 8 d8_45 := g8 (hh 78 297 [0x56493cf3fa33fbbe,0x4fe902322fef5fd7,0x4ff01ea6befe1a40,0x2533fe2cce91c4bc,0x67473bfbfbfbbf40,4278088597]) (by decide +kernel)
def d8_46 := st 6 [0x3e0317a11030d0ef,0x7486062f40c402f4,0x608020fd07018107,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_46 : LevelN true tar 8 d8_46 := g8 (hh 90 299 [0x7e3f2afee6782553,0x4ce70439ce702127,0x5e6cd99ce53a381d,0x72bf9ce7039ddd6e,0x40b9b37f7f7eb99c,0x307f7be1259e6cd9,0x14acd9b3669c7f06,0x4e73394602573ee7,330662280569]) (by decide +kernel)
def d8_47 := st 6 [0x5d0497a4404818fd,0x140c5e91412063e4,0x103118f922818b92,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_47 : LevelN true tar 8 d8_47 := g8 (hh 156 305 [0x777dce73bfe37707,0x3aeddfdaeb77726f,0x4efe0b3942ce0aba,0x5c9bf933933933bf,0x39ce1d059c00e19,0x3f9c99c99c99dfce,0x8c4dc98239ca70,0x3f801f93fe70039c,0x7c01029ff264c993,0x4efe7048a6e01d3b,0x7e703bf9c99c99c9,0x264c99c99c99c99d,0x4dfdfdfdfc993260,0x4e739339cb93264c,8971818297620467]) (by decide +kernel)
def d8_48 := st 6 [0xb04818fd23818bd,0x240c7683812063f4,0x63ec16061c1fa110,459456]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_48 : LevelN true tar 8 d8_48 := g8 (hh 67 319 [0x3bf9aebffe1185fe,0x6b9c295fdfdfdfce,9684196402555196,0x70934d7fbdd8bf7f,0x7dfda301369ff7f7,0x7bfb8e14a52bfbfb,0x665366933587f7]) (by decide +kernel)
def d8_49 := st 6 [0x3f28018bf27818bf,0x317e062917e06289,62371619881420]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_49 : LevelN true tar 8 d8_49 := g8 (hh 37 322 [0x23df1dbacce8dbed,0x418f1bc725d3e8f7,2307032376]) (by decide +kernel)
def d8_50 := st 6 [0x11031de0e03040fb,0xc207f018be5f838,0x4081fc063197c063,396]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_50 : LevelN true tar 8 d8_50 := g8 (hh 62 323 [0x66042cd42fc99626,0x1fc0fbaebb23bbd0,0xbfbd7f5eb249e79,0x782409fd204c2719,503]) (by decide +kernel)
def d8_51 := st 6 [0x6f33018bf63840bf,0x440c673b82206081,0x6349dc11031a4ef0,1088]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_51 : LevelN true tar 8 d8_51 := g8 (hh 123 327 [0x37226fe0a34c2893,0x4c67828b391d6bed,0x233dccf70434d5fc,0xcf28cf19e33c679,0x30a5fdebfaf5550c,0x504fe6a5029a6a68,0x28fdc38029a6a7c,0x3802467d467b8dc6,0x2f5530c28cf02838,0x161852fe87054abf,0x528281352812335,596424]) (by decide +kernel)
def d8_52 := st 6 [0x1103324ef08b20af,0x440c6b3b422c92bc,0x6099ce11031bcef0,1088]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_52 : LevelN true tar 8 d8_52 := g8 (hh 162 338 [0x57ffbfbff5eaa2b7,0x51b705731805216e,0x7dfdffaf575674ae,0x7feafd5ffe14f9ff,0x140aea675630a52b,0x4a186fe5295c70a5,0x335700ae1539abaa,0x3570a84ec6148030,0x1fdfdde8d0340556,0xc1c8606b519b371,0x4040c5a8c4623da8,0x1519852a6147985a,0x7bd7ae63860681a0,0x7bf9c6310f0c6217,7]) (by decide +kernel)
def d8_53 := st 6 [0x6391de1138018ef,0x500c5e819945f844,0x20304cf7031d8bf3,2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_53 : LevelN true tar 8 d8_53 := g8 (hh 56 348 [0x6663f07f029e9f81,0xcdf9b8053de15a9,0x2ab9b5d1c856e614,0x77f47394efe5ce7f,74655]) (by decide +kernel)
def d8_54 := st 6 [0x3f3c018bf65818bf,0x617e351c97e351c1,1761057161452]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_54 : LevelN true tar 8 d8_54 := g8 (hh 26 352 [0x3c067dc68e4ba639,1203748335]) (by decide +kernel)
def d8_55 := st 6 [0x111a81cef03b38bf,0x1c267f8486a073fc,0x395ecf0397e350,26]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_55 : LevelN true tar 8 d8_55 := g8 (hh 46 353 [0x4c010f31bc513be7,0x3d649fc8aebde161,4760316868093]) (by decide +kernel)
def d8_56 := st 6 [0x6f6901cbf6881cbf,0x7c6e382dc22071b1,928049546512229]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_56 : LevelN true tar 8 d8_56 := g8 (hh 47 354 [0x40f0dd7f5fdddc37,0x71032d62b147053e,0x4544ce8fa31f1f]) (by decide +kernel)
def d8_57 := st 6 [0x3f058dcb703b50bf,0x397e4e0397a0e1b9,1838366579360]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_57 : LevelN true tar 8 d8_57 := g8 (hh 63 356 [0x35b0b31581663def,0x58b1b63d2e4a858e,0x7cfef42117a2c558,939895]) (by decide +kernel)
def d8_58 := st 6 [0x3d6b8e0bf1d0e0bf,0x397c0e1c17e4e1c1,867703937792]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_58 : LevelN true tar 8 d8_58 := g8 (hh 65 356 [0x74baae1b2e6d4652,0x7ef5fd7ac93f8b89,0x22c642b31b6408b1,464]) (by decide +kernel)
def d8_59 := st 6 [0x3f6d01caf6c81cbf,0x49de3a1c93e3a1c9,1873537155299]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_59 : LevelN true tar 8 d8_59 := g8 (hh 112 358 [0xe0b04dd15d492fe,0x152b894942353738,0x70b3cc6e0a72b970,0x4fc008e8e8e8e740,0x7c0a4c1659c50164,0x38e6e72b90b5cf,0x23537244a9544a4e,0x2254ae2527b2a5c8,248064298]) (by decide +kernel)
def d8_60 := st 6 [0x76d97e3a0881cef,0x7cba072f4741027c,0xf0765fb700e5]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_60 : LevelN true tar 8 d8_60 := g8 (hh 69 366 [0x5ba7def4333c2d73,0x5fba5cb8c77f2040,0x2c73ee73a7bb8e1,0x1d03fa7f1ddc9bf7,0x5a67fc1d7bd3047]) (by decide +kernel)
def d8_61 := st 6 [0x11038ecef1e0ec9f,0x4478073bdba072fc,0x32701cfd070f09f0,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_61 : LevelN true tar 8 d8_61 := g8 (hh 50 371 [0x400b54e3942e138e,0x39cfe60b94d0b8cd,0x205ce6ffe8be3fc1,0x4e9faf9205c2612,2219]) (by decide +kernel)
def d8_62 := st 6 [0x7079f60e0581cfb,0x400e5f93c0e5f82c,0x3948bf03944bf2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_62 : LevelN true tar 8 d8_62 := g8 (hh 30 373 [0x78e8a599747b99fd,15634913469]) (by decide +kernel)
def d8_63 := st 6 [0x3f2b01c9f2b01cbf,0x61f6580393e58039,400283964506336]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_63 : LevelN true tar 8 d8_63 := g8 (hh 85 373 [0x7afebd649fc7f5fd,0xdc5f180709c58fe,0xdc62da8da04747d,0xce05d66e916048b,615227270576135]) (by decide +kernel)
def d8_64 := st 6 [0xd039de0e0681cfb,0x1cfb071740e7e844,0x783822073bc1c100,235467]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_64 : LevelN true tar 8 d8_64 := g8 (hh 34 375 [0x9bf705d27fd3c0f,0x9a82e332ea5e2ff,0xbc4e77a1980e]) (by decide +kernel)
def d8_65 := st 6 [0x100383cfb3101cbf,0x400e7f0440e0f3bc,0x39fc630397c630,6402]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_65 : LevelN true tar 8 d8_65 := g8 (hh 57 377 [0x2f335e1779875fd,0x5eb24fe047cc7c73,0x4d19f3022c7f7afe,16392559]) (by decide +kernel)
def d8_66 := st 6 [0x660397e650801cfd,0x1dbc7784420073bc,0x7039de116f15e110,1115]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_66 : LevelN true tar 8 d8_66 := g8 (hh 49 381 [0x322940be4c2f5355,0x2cb3545017b9b6fb,0x59d286dd48207198,767695069904250]) (by decide +kernel)
def d8_67 := st 6 [0x113381cee08b7caf,0x240e77044d2073bc,0x73bc226c039de113,564160]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_67 : LevelN true tar 8 d8_67 := g8 (hh 124 383 [0x7a955d5d53ff01b7,0xf1445056efeffd7,0x5fa6a957ebd5543,0x514451143fa17f9f,0x614d4f94b431142,0x738a01437e3700e0,0x7ebd54c31c038029,0x14ac30a8a014fef5,0x752aba90053ce405,22095619028586]) (by decide +kernel)
def d8_68 := st 6 [0x70039de110384ce7,0x1cbf0881ce477844,0x72fc2407099ee760,7680]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_68 : LevelN true tar 8 d8_68 := g8 (hh 81 394 [0x18d9b3712689a3bd,0x57af6386060fc2c3,0x530072cc311887f7,0x99861261809803d,0x806217862689a03,0x43de18e9ccc01d40,0x2c7458418f9f7b9b,9127]) (by decide +kernel)
def d8_69 := st 6 [0x3f608209f600209f,0x7b847f700de0e1f1,2130953]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_69 : LevelN true tar 8 d8_69 := g8 (hh 129 404 [0x2d972e5b3172a33d,0x32e55cb662e5774c,0x2c5e5cb33b84ae69,0x2cc62118b22e60b4,0x678552b1a62c6964,0x6e704b26e771bb8e,0x7f7afebc6cb9edba,0xab02cf0b244]) (by decide +kernel)
def d8_70 := st 6 [0x3ee41fdc63fb887f,0x51fc94082f41c432,28]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_70 : LevelN true tar 8 d8_70 := g8 (hh 113 405 [0x6771bbaecf0b233d,0x5fdebfa85b859249,0x720eccb231c6e35d,0x3fbd7913de766f32,0x6c2dd7c127351822,0x518acd92ddfeb22d,0x1572d98b9519e967]) (by decide +kernel)
def d8_71 := st 6 [0x105eb987f2d020bd,0x7988105bb9c7f2e8,14855]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_71 : LevelN true tar 8 d8_71 := g8 (hh 122 407 [0x2a33d6cf5cab15b5,0x7dc565cb95b4b312,0x64dec2ceffdddd8d,0x5c33832d3b77f77d,0x4c5ca8cf6efff6ee,0x5cab6ab15785972d,0x149ecc6d519e765c]) (by decide +kernel)
def d8_72 := st 6 [0x3f32820bd31820be,0x497a097497e45221,2011205454144]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_72 : LevelN true tar 8 d8_72 := g8 (hh 60 407 [0x1a742d98ee95dd3d,0x2e5c965cb6d64261,0x178ddc0ef575dc96,0xd9e966065e6e51a,0x3065e699dc2713ee,0]) (by decide +kernel)
def d8_73 := st 6 [0x3b05914bf22974bd,0x297e45061760b229,3944734052]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_73 : LevelN true tar 8 d8_73 := g8 (hh 87 408 [0x1ce01b39339dc6ee,87801425034970111,0x7d6db533ad09a4d3,0x5166d25494150cc4,0x19984f66565c4364,0x55aeba8dd224ce43,145902262]) (by decide +kernel)
def d8_74 := st 6 [0x5a3f8448a57bb07f,0x78448c5782c8c5db,15239]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_74 : LevelN true tar 8 d8_74 := g8 (hh 123 412 [0x2b95b4b3d20b233d,0x4da6988038dc652,0x33db0cd4ed326d18,0x112627f7afebc6ca,0x494d9eb18abd4602,0x5ebfaf5b5e37e335,0x462291569e3f003f,11491739038]) (by decide +kernel)
def d8_75 := st 6 [0x124fbbc7f04938bd,0x49de110499cee2b0,0x8824d277044126]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_75 : LevelN true tar 8 d8_75 := g8 (hh 100 417 [0x5ac866e6e1b2e5b5,0x59b6b3d25570591b,0x686cb96cc5caa371,0x3f3433935577a7bb,0x41783d909fcd6c86,0x2ef40bc1ea77a46e,0x551590d04d0cecd5,0xd901b21409a82]) (by decide +kernel)
def d8_76 := st 6 [0x1136024ef08bc0af,0x24e467844126f3bc,0x3c87f788fe110]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_76 : LevelN true tar 8 d8_76 := g8 (hh 67 423 [0x21a59be2cf7859ef,0x534c1783d5d03b3d,0x506616433d37b21,0x5919f767aaf5195,92025631707]) (by decide +kernel)
def d8_77 := st 6 [0x1457bcc7f08924af,0x7bd07f0892ca7089,15687]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_77 : LevelN true tar 8 d8_77 := g8 (hh 114 426 [0x2bd4657ecf3b3d46,0x3ecf9b237cb3d631,0x743a87ebf8dc6ea3,0x7debfaf8b388710f,0xdd6d41b56d1ab6b,0x67b02cf5d967dad9,484522]) (by decide +kernel)
def d8_78 := st 6 [0x2f31828be2c0289f,0x382267051dc117b1,0x138028cf089a4147,2]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_78 : LevelN true tar 8 d8_78 := g8 (hh 98 429 [0x4f7abdefd9b62b1b,0x1aadaa7e07b3fafd,0x50d54d57bd5ef7b2,0x57bd5ef8b3c6cef2,0x767f2b3d42a1ab9a,0xdb21ac9af4b3c]) (by decide +kernel)
def d8_79 := st 6 [0x3f27134bf05bdcbf,0x117e4f2697e4d1c1,121570838949]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_79 : LevelN true tar 8 d8_79 := g8 (hh 37 430 [0x76be572e5f1d15d1,0x2e5eb9dee37deedb]) (by decide +kernel)
def d8_80 := st 6 [0xb2e97e0e05830f3,0x7c165f2dc165d2f4,0x713c9f0702c9e6]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_80 : LevelN true tar 8 d8_80 := g8 (hh 85 430 [0x19ce657306cdd859,0x390cc4f8dc6fd339,0x37585bbbd8383333,0x196d562b7fdf00f7,0x7d7fb8b76bdeb67a,1461111]) (by decide +kernel)
def d8_81 := st 6 [0xb3097e0e0593cdb,0x7c16662dc16632f8,352523659774500]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_81 : LevelN true tar 8 d8_81 := g8 (hh 53 433 [0x623a292ddaad959b,0x166d59567ab157aa,0x4b247678d98b66c,0]) (by decide +kernel)
def d8_82 := st 6 [0x723f82df25ebe07f,0x21fca45127df23eb,31]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_82 : LevelN true tar 8 d8_82 := g8 (hh 114 434 [0x28c565d165cf57ae,0x2f57757559eadaaf,0x7775755972e8b24c,0x62cb973fbd7f5fc6,0x335b36b6afef5fd7,0x45caa370b3c2c86c,5862361]) (by decide +kernel)
def d8_83 := st 6 [0x264fbf07f05becbe,0x414c9f2c14cbf2b1,1445598181]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_83 : LevelN true tar 8 d8_83 := g8 (hh 122 434 [0x17abaacf562af558,0x45fd7cf16cba6cf6,0x7bfefef5fd7f9e75,0x3622c922fedc5bee,0xb1362316c2d1648,0x598f5eb2019673c9,44232]) (by decide +kernel)
def d8_84 := st 6 [0x7f07150bf2c1509f,0x7bf87f2b1609f7e8,2819081]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_84 : LevelN true tar 8 d8_84 := g8 (hh 104 434 [0x1660d9916631562c,0x5991663d7ac5cf48,0x2db59b8b8bc8c0f3,0x723757eccb6d6d8f,0x43b5972b6d6624aa,0xb326cf0b38bc32]) (by decide +kernel)
def d8_85 := st 6 [0x7f2b3f89f2b3fc9f,0x4030db80830be800,0x404b00c3781c5]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_85 : LevelN true tar 8 d8_85 := g8 (hh 107 436 [0x5c8dd57bd98c0b3d,0x317ac4b2e5b3172a,0x532b31eaf7b322cc,0x233d8ab158a4a86c,0x26ab02cc3b36b716,0x8ab158366310d9]) (by decide +kernel)
def d8_86 := st 6 [0x1f818fe5806408de,0x413e0e2c1360e2c1,2209092182053]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_86 : LevelN true tar 8 d8_86 := g8 (hh 221 436 [0x71795486cc4d8361,0x2ab3d8af5c16486c,0x2e1b045c6e32d972,0xf5b685b90bacd6a,0x3bbfd7af6ee3faf0,0x445debfa8cc648db,0x1b36f6edec85baf4,0xb1efb2b0b3df6b6,0x6458a9b05191482d,0xc8b2142636169d8,0x94224960598c4b3,0x222525624ab142d,18229915]) (by decide +kernel)
def d8_87 := st 6 [0x3d2c40c9f2c4089e,0x20fe630617c5d061,237836272]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_87 : LevelN true tar 8 d8_87 := g8 (hh 136 437 [0x11b044a4163614d8,0x642ed340f53fa5fa,0x67e97e92222494a2,0x26cdb158b9549486,0x3bf739ce1bf73d97,0xda4eddefddf707b,0xb31eddffeddd77e,0x2cc5612a1b39a59e,0x3d748b3179599d60,46]) (by decide +kernel)
def d8_88 := st 6 [0x7f06974bd08968af,0x71ba0e06974dd828,63815958102437]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_88 : LevelN true tar 8 d8_88 := g8 (hh 166 438 [0x392c9faaca9eaf46,0x4ffbbffcb42cee37,0x78d76efeedddc07b,0x3afebd57ffdcae1b,0x2d4b85c6e333cf69,0x5b3afebe5c242ef3,0x6fff90a5c1b5a5e7,0x5cfffb925ddb82d,0x1dba5c093f97fcb5,0x15ac836f3b97036d,604]) (by decide +kernel)
def d8_89 := st 6 [0x7b070441a67c145f,0x49de110699cee828,0x8834d2770441a6]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_89 : LevelN true tar 8 d8_89 := g8 (hh 147 442 [0x4b00b8571d238240,0x5a3a5a5a04b4b400,0x3b000960016971a1,0xd7722870a76436f,0x519fdebfaf0501bf,0x2cdadd59fdebfafe,0x26b678d9f7a7fbd2,0x7bd2375e081d90e2,0xacf1b3ef4f041ea,0x56438b3054155]) (by decide +kernel)
def d8_90 := st 6 [0x11069bcef08c18af,0x74ba5c2f4ba5c2fc,409157368220613]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_90 : LevelN true tar 8 d8_90 := g8 (hh 92 462 [0x21cc9be2cf7859ef,0x391b8736600767bd,0x5c6eee37fc6eee37,0x7e7ec4edc6e345bb,0xfff9dfdebfaf8cf,0xae4c99d1694f4]) (by decide +kernel)
def d8_91 := st 6 [0x7f84174bf83974bf,0x2974fd08974af840,62372475519428]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_91 : LevelN true tar 8 d8_91 := g8 (hh 99 465 [0x3b75f6c6fec6eeee,0x6cd959118ea3237f,0x1c6e371b8cf64960,0x3f3fbd7f5ea4afc0,0x4dfddf4c1719a61,0x7264d61769aeffbe,0x14c1749f01ba6eef]) (by decide +kernel)
def d8_92 := st 6 [0x3d83974bd2e840bd,0x697a5d1c97a5d849,802725781765]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_92 : LevelN true tar 8 d8_92 := g8 (hh 158 470 [0x499c9e86fee1ff86,0x3ff01ee7fddffdc9,0x7eef7777efb9feb7,0x77776db87771bbbf,0x38773bffdddd56ee,0x7eefeee739c9e867,0x3fe726ee7001ee6e,0xc30dfdfcae705c2,0x19b82ddded118e37,0x7ef807bb75ff3833,0x7dc1ec2cefc6fdd7,0x6b867065a76ef7ee,98565853]) (by decide +kernel)
def d8_93 := st 6 [0x3f0718cbe08974ad,0x381c11339dc0e329,0x6089acef07044d27,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_93 : LevelN true tar 8 d8_93 := g8 (hh 197 477 [0x43fe036e371b8dc6,0x5f4dfc19a98bf7ff,0x700feefdff7c03fb,0x7f87bffdf4d7effb,0x27de875a7e1e8ade,0x7bdef42dd5ec5031,0x33e1d198dbae5ec7,0x7abd0e24d55de877,0x70ef77bffc1873ff,0x7c3a537b7577a1ff,0x50e2cf82abbd0ef4,0x5ea3ffc1893fff57,0x3d2e986ffbdff877,0x39818b343a730]) (by decide +kernel)
def d8_94 := st 6 [0x11371de0e36844ef,0x44e067844be53838,0x858fe118515e0e0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_94 : LevelN true tar 8 d8_94 := g8 (hh 162 489 [0x18282687867c66d8,0x4c6ef4b920ee818d,0x18f343c5302e08c,0x6db546f7859ef5dd,0x649fe371ba8d76b6,0x9bd74fe879e7d43,0x7eda82fef5e9642f,0x27eebf878e7c3a93,0x3ffe1eb9f50b7bfd,0x52ea83ff0f2cc6dd,0x68db8fbdbff87a66,0xf662c4b33acfdf]) (by decide +kernel)
def d8_95 := st 6 [0x2708984af30840bf,89617926855922449,435544298856609]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_95 : LevelN true tar 8 d8_95 := g8 (hh 166 493 [0x6371a2e8e620759c,0x79fdebfaf252fe01,0x6371ba8d7727e7e3,0x3ccd3f3fa1d43f5f,0xd5b5fdebfaf8b21,0x5fd7ac50b755b56d,0x5021149fb3aa56e,0x42fa9645776e9080,0x1450f8cca115dadc,548802]) (by decide +kernel)
def d8_96 := st 6 [0x100799e640803cde,0x1c1e770461857844,0x73bc2269079dc113,563905]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_96 : LevelN true tar 8 d8_96 := g8 (hh 142 500 [0xa42250f9cc80f53,0x5dda870a65644443,0x703b79003f220b2b,0x7d27cfdf92a8741,0x295bbfa36e3ef6ff,0x5efd0f7cdfd43db3,0x296e87d67d50b75f,0x23f43e137f50f74d,0x53b70fbcff54ffd,0x399783ffe87da7de,551305011]) (by decide +kernel)
def d8_97 := st 6 [0x653197e6d0883cef,0x78ca632fa1a102fc,0x314040fe31c34207,12]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_97 : LevelN true tar 8 d8_97 := g8 (hh 57 508 [0x63d38c1fa983d6e9,0x500df38e62bbabba,0x29cd9ec543ac798b,0x13806f9c798d642f,27799281791]) (by decide +kernel)
def d8_98 := st 6 [0x7f32990be0898cae,0xc3caf08994af870,147757473217]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_98 : LevelN true tar 8 d8_98 := g8 (hh 137 509 [0x7a3ea1fafe3e3ea3,0x75f1642f73428b37,0x232a92a48c97f7af,0x736465f281da6a21,0x3d60d9ea31d90be4,0x659cd9ea957a8cf6,0x779d91bd779ef642,0x2cef750dd0767bd9,0x590facd5dd0b678,22288659]) (by decide +kernel)
def d8_99 := st 6 [0x69081dc1134840ef,0x3cef089b02077844,0x7044207233c22103,288758222]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_99 : LevelN true tar 8 d8_99 := g8 (hh 97 511 [0x282a27ba0119ef41,0x5dd00d678591f500,0x550544c2c87da6a0,0x3ed064ced0f54c6e,0xca988127d4376c1,0x52dcecf2b24166d4,0x3aa95fdffaf5ea54,43]) (by decide +kernel)
def d8_100 := st 6 [0x67099cc11339bcee,0x48ee089c0ce77044,0x2bcd06f2bc22673,1122]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_100 : LevelN true tar 8 d8_100 := g8 (hh 212 518 [0x3fbff5ea0aea91b7,0x5fff54f557b7efff,0x720639aa37bc2cf7,0x5ebf7afdebf2fded,0x6026851e6fef515f,0x6fea0a0bfbd7a590,0x46abbcaf7a00b67b,0x5ef0b3de7650606c,0x7abdeabbca818e6a,0x7f55fff551044cac,0x71f185b8cbd56fdf,0x4a957ebd552a1abf,0x61a41954afef1]) (by decide +kernel)
def d8_101 := st 6 [0x680884ce708c44af,0x3c23122b423122bc,77139080929893]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_101 : LevelN true tar 8 d8_101 := g8 (hh 278 523 [0x7f7afebd54aa1fe3,0x2a92a8c348aa357e,0x4651b859ea1eaf5b,0x7efd51f18db5486c,0x3fbd7f5e7e0c14c0,0x2818d46a07d48de3,0x695d41839a829333,0x295f868a7d4afe9,44515127807652,0xc3f0ea57f4ea9d7,0x63ff9a81b735031f,0x15fd3aa75f9a8e3f,0x3e2009fe1c898750,0x79ebffc3ff4eb8c,0x7431f1b9e863ff3d,0x57f52b7430534079,0x647c630054ce47f7,0x653f7ebff053f0cf,0x573e7e18fbfbbdcf,0x7f3f1fb81ae63181,1397651]) (by decide +kernel)
def d8_102 := st 6 [0x67349bcaf369a4af,0x462a693b02269099,0x2349d811891a4ee0,1122]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_102 : LevelN true tar 8 d8_102 := g8 (hh 287 539 [0x4fcb02149a9614a5,0xcf4b19e94aa52c2,0xa953bca1961774b,0x77e00929c9fb9e96,0x32656ea2b7defffd,0x571bf3f7fc42b310,0x50b77bdec5b8dc6e,0x7885a620d9f710fe,0x519fdfc4353e2189,0x537f5ed7eff8dc6e,0x63ff886e61849852,0x54fea87faf1f1f50,0xd7f43aa7f5f1654,0x6a47c6c82a0cc9a3,0x4005327f8c143183,0x20a6cdfdebfaf0f1,0x752bfa74aea0c3cd,0x1853a9014afc3493,0x35030b718f80fa86,0x53aa75c00038f87e,0x7e9d53ae1f8752bf,0x101cff0e54c3a815,9005137577494078]) (by decide +kernel)
def d8_103 := st 6 [0x14349dc11899a4ee,0x24ee8b044d277046,0x7044d8693b823173,3578442]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_103 : LevelN true tar 8 d8_103 := g8 (hh 229 559 [0x38f8892621e98c63,0x5f18433d0c45f318,0x1118cff5ff8700ff,95482826135150229,0x3e22f9f18c45f318,0xa14c98c00d7318c,0x77f531c1521faffc,0x2aa727e1c046f3,0x46b3e2259887e7ff,0x387e1c1e82bdffa8,0x6f7fe0cb9f7a981b,0x4f6b3de367abfaff,0x5b7effaf554b5b8d,0x2c9a952a0b7552bf,0x6046f358118cd604,0x256047b3540add2a,0x55bf2b74bba8b2a5,0x55024a6a1fa9b6c2,11411261737]) (by decide +kernel)
def d8_104 := st 6 [0x693795c11349bcee,0x40d277044d213398,0x72bc2269391dc113,6797]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_104 : LevelN true tar 8 d8_104 := g8 (hh 246 578 [0x3fbff5ea0aea91b7,0x2dbaa52aebd4a2b7,0x6a5280382bfdee98,0x29f10e4d436e3e3f,0xce62329f116cc44,0x99db88ea62399f1,0x7edf95d41889a82a,0x5fadfadfbabf0d34,0x71024ff0e6cfdbf5,0x237bc2cf7a1ffb7e,0x73443b37f51d4235,0x6e7c4693e22e9888,0x21519bfb5fabf711,0x27d120cde9643133,0x3defef50505fd123,0x591aaf50afea0076,0x5ef0b3de76448f31,0x78d9efe167a8546a,0x6bfaa7aa89226567,0x1fafffa97abfeab]) (by decide +kernel)
def d8_105 := st 6 [0x118c15c113504ce7,0x3c231a2bc23192bc,0x884cd6739bcd65]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_105 : LevelN true tar 8 d8_105 := g8 (hh 223 587 [0x31af7b3deabd79d9,0x51f557ebf8f8f8d4,0x68754febe2ca953f,0x465505419b34635f,0x294a0aa4d4a571b,0x7f7afebceca9eb3a,0x2b8dc600674d5174,0x7952afd7aa94a9ea,0x33e7229f954afef3,0x15fab892e7d40a00,0x5432a82a55174a3f,0x56d500684d541559,0x26ad7e1944993ea4,0x2a4ad859127cd127,0x2894a6365c61519]) (by decide +kernel)
def d8_106 := st 6 [0x118d95e113646cef,0x1cda6c2bcd86f2bc,0x8c70ae089b0267]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_106 : LevelN true tar 8 d8_106 := g8 (hh 149 595 [0x7ebd4a5fc6fc60fd,0x2bf51f94a50cfef5,0x6fffc01a33904a73,0x3036eae253985bab,0x75051f9554a52961,0x2935edde8034a727,0x7ffa895a6fefea89,0x7eaba8ff5e3e3e35,0x46bfbd7f5f1654a9,1460641635537]) (by decide +kernel)
def d8_107 := st 6 [0x118e95c6d0884ce7,0x3e3e1123e3c1123c,0x884cdc739bcdc5]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_107 : LevelN true tar 8 d8_107 := g8 (hh 252 600 [0x334437355b55255,0x1b22579bd6bf2309,0x51b6a9159ea895a6,0x27f47d55fafe3e3e,0x6bfa1d53faf8b2a5,0x1baa9541506a4d18,0x254feabaabf5fc6e,0x5b556bfbd7f5f165,0x600794cfca552ada,0x4a92254a5528948f,0x28948952a894a2ca,0x1f5095660a552549,0x40ab9abf5295c4b1,0x5b54015731b20a52,0xb35f86512ccfa92,0x544bb33b24ad859e,0]) (by decide +kernel)
def d8_108 := st 6 [0x21379de11901bced,0x4af08c84de76846,0x7099ce119095a119,1101]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_108 : LevelN true tar 8 d8_108 := g8 (hh 198 606 [0x29fdffaf5674a0b7,0x7fd53d55c48730b7,0x9467d5c4893eaef,0x7122ce6dd5d4a0b7,0x60b712e4fffc4a33,0x554afd4aeae371b8,0xbecd5630fef5fd7,0x43533ea57ece95d4,0x371b8c0ce94ce95f,0x214ffe20698db8dc,0x2ea509367631ffe2,0x1d70fc3a95fb3a67,0x67f873a7d4afd9d3,0x1ff675e2e99d7102,0x17a7dc42d6ef7ffc,0x34fffdfdfd44c331,0x1fa25d9bc4a53e24]) (by decide +kernel)
def d8_109 := st 6 [0x133918e113804cc7,0xc22578464457844,0x8c94ae08c90af9]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_109 : LevelN true tar 8 d8_109 := g8 (hh 273 610 [0x56b6b6b6bde167bd,0x7d5063bfbc6e3751,0x36431d342b53123c,0x6167beedbb7af489,0x232af7859ef4ad7b,0x489f51044ff1b8dd,0x578590c7cd0adcc4,0x78550c8cd3f2bd1b,0x4d642bb35463b36a,0x637184933104cc61,0x21919a01929857a7,0x77e07b65fe8957f5,0x29f86fc67f5ef22,0x73f3d7df24213f75,0x424a9882a630c497,0xa448fcfea19399f,0x2aea3fd78f8f8d79,0x2fef5fd7c5952a7f,2875906619]) (by decide +kernel)
def d8_110 := st 6 [0x2f08c9caf08c98af,0x515e119495e11941,151048127026]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_110 : LevelN true tar 8 d8_110 := g8 (hh 159 613 [0x7d785952a52b8dc6,0x37e35dc9f859fdeb,0x1529fdebfaf552a8,0x48c8ddb55daaff1b,0x12c857e6f64fc80d,0x5d7ecf1b237aef23,0x1959b0b36d679d91,0x7f47d55fafe3e3ea,0x325fdebfaf8b2a54,22320420]) (by decide +kernel)
def d8_111 := st 6 [0x7f08cb4af08cb0af,0x11fe603fcbc7f970,38]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_111 : LevelN true tar 8 d8_111 := g8 (hh 133 614 [0x7ebcecabbd0ea1b7,0x7afebd55316efef5,0x36aae7abbffcacfe,0x7f5f22c93f956495,0x3708b8ddd0a47f7a,0x76e889ce7f7afebd,0x32cf1b3d5c4444]) (by decide +kernel)
def d8_112 := st 3 [86447891692701823]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p8_112 : LevelN true tar 8 d8_112 := g8 (hh 117 615 [0x7d7a94ff8dddc6ee,0x5d7f77dce739fdeb,0x37771bbaeeffbee4,0x7707f77dce73a2dc,0x7f7fdf707f77effb,0x6be45fe7f0edeffb,652777353055]) (by decide +kernel)
set_option maxRecDepth 18000 in
def d8 := (((((((d8_0 ++ d8_1) ++ (d8_2 ++ d8_3)) ++ ((d8_4 ++ d8_5) ++ (d8_6 ++ d8_7))) ++ (((d8_8 ++ d8_9) ++ (d8_10 ++ d8_11)) ++ ((d8_12 ++ d8_13) ++ (d8_14 ++ d8_15)))) ++ ((((d8_16 ++ d8_17) ++ (d8_18 ++ d8_19)) ++ ((d8_20 ++ d8_21) ++ (d8_22 ++ d8_23))) ++ (((d8_24 ++ d8_25) ++ (d8_26 ++ d8_27)) ++ ((d8_28 ++ d8_29) ++ (d8_30 ++ d8_31))))) ++ (((((d8_32 ++ d8_33) ++ (d8_34 ++ d8_35)) ++ ((d8_36 ++ d8_37) ++ (d8_38 ++ d8_39))) ++ (((d8_40 ++ d8_41) ++ (d8_42 ++ d8_43)) ++ ((d8_44 ++ d8_45) ++ (d8_46 ++ d8_47)))) ++ ((((d8_48 ++ d8_49) ++ (d8_50 ++ d8_51)) ++ ((d8_52 ++ d8_53) ++ (d8_54 ++ d8_55))) ++ (((d8_56 ++ d8_57) ++ (d8_58 ++ d8_59)) ++ ((d8_60 ++ d8_61) ++ (d8_62 ++ d8_63)))))) ++ ((((((d8_64 ++ d8_65) ++ (d8_66 ++ d8_67)) ++ ((d8_68 ++ d8_69) ++ (d8_70 ++ d8_71))) ++ (((d8_72 ++ d8_73) ++ (d8_74 ++ d8_75)) ++ ((d8_76 ++ d8_77) ++ (d8_78 ++ d8_79)))) ++ ((((d8_80 ++ d8_81) ++ (d8_82 ++ d8_83)) ++ ((d8_84 ++ d8_85) ++ (d8_86 ++ d8_87))) ++ (((d8_88 ++ d8_89) ++ (d8_90 ++ d8_91)) ++ ((d8_92 ++ d8_93) ++ (d8_94 ++ d8_95))))) ++ (((((d8_96 ++ d8_97) ++ (d8_98 ++ d8_99)) ++ ((d8_100 ++ d8_101) ++ (d8_102 ++ d8_103))) ++ (((d8_104 ++ d8_105) ++ (d8_106 ++ d8_107)) ++ ((d8_108 ++ d8_109) ++ (d8_110 ++ d8_111)))) ++ d8_112)))
set_option maxRecDepth 18000 in
theorem p8 : LevelN true tar 8 d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_0 p8_1) (LevelN_append p8_2 p8_3)) (LevelN_append (LevelN_append p8_4 p8_5) (LevelN_append p8_6 p8_7))) (LevelN_append (LevelN_append (LevelN_append p8_8 p8_9) (LevelN_append p8_10 p8_11)) (LevelN_append (LevelN_append p8_12 p8_13) (LevelN_append p8_14 p8_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_16 p8_17) (LevelN_append p8_18 p8_19)) (LevelN_append (LevelN_append p8_20 p8_21) (LevelN_append p8_22 p8_23))) (LevelN_append (LevelN_append (LevelN_append p8_24 p8_25) (LevelN_append p8_26 p8_27)) (LevelN_append (LevelN_append p8_28 p8_29) (LevelN_append p8_30 p8_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_32 p8_33) (LevelN_append p8_34 p8_35)) (LevelN_append (LevelN_append p8_36 p8_37) (LevelN_append p8_38 p8_39))) (LevelN_append (LevelN_append (LevelN_append p8_40 p8_41) (LevelN_append p8_42 p8_43)) (LevelN_append (LevelN_append p8_44 p8_45) (LevelN_append p8_46 p8_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_48 p8_49) (LevelN_append p8_50 p8_51)) (LevelN_append (LevelN_append p8_52 p8_53) (LevelN_append p8_54 p8_55))) (LevelN_append (LevelN_append (LevelN_append p8_56 p8_57) (LevelN_append p8_58 p8_59)) (LevelN_append (LevelN_append p8_60 p8_61) (LevelN_append p8_62 p8_63)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_64 p8_65) (LevelN_append p8_66 p8_67)) (LevelN_append (LevelN_append p8_68 p8_69) (LevelN_append p8_70 p8_71))) (LevelN_append (LevelN_append (LevelN_append p8_72 p8_73) (LevelN_append p8_74 p8_75)) (LevelN_append (LevelN_append p8_76 p8_77) (LevelN_append p8_78 p8_79)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_80 p8_81) (LevelN_append p8_82 p8_83)) (LevelN_append (LevelN_append p8_84 p8_85) (LevelN_append p8_86 p8_87))) (LevelN_append (LevelN_append (LevelN_append p8_88 p8_89) (LevelN_append p8_90 p8_91)) (LevelN_append (LevelN_append p8_92 p8_93) (LevelN_append p8_94 p8_95))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p8_96 p8_97) (LevelN_append p8_98 p8_99)) (LevelN_append (LevelN_append p8_100 p8_101) (LevelN_append p8_102 p8_103))) (LevelN_append (LevelN_append (LevelN_append p8_104 p8_105) (LevelN_append p8_106 p8_107)) (LevelN_append (LevelN_append p8_108 p8_109) (LevelN_append p8_110 p8_111)))) p8_112)))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g9 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 675) (nx := toC16 d8) hs cfg p8 (by decide +kernel) rfl
def d9_0 := st 3 [6227370322710655]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_0 : LevelN true tar 9 d9_0 := g9 (hh 307 219 [0x31c1c1c1c1c831b4,0xfa47d20e0c2d070,0x2d1d1ca8fa2a3e9,0x340364e0418e4747,0xe5be08f9f5c0801,0x427d72df141c1c1c,0xd9300364c70603,0x63438318e0e0e0e0,0x341c18e350631b41,0x515151a91f0c7061,0x72da6a03570638f,0x4b68a0c63838036a,0xb474747d23509ab,0x1a8d05a351a91d1c,0x3e4c00f931c180e,0x7f1f1f1a8c638380,0x3ef5e3e346df1f46,0x3e57caf95f2f97dc,0x2f96bf5e766d7ca9,0x5250a31afef5e1da,0x36da48d1a3461646,1362]) (by decide +kernel)
def d9_1 := st 3 [0x16002fc303f85c7f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_1 : LevelN true tar 9 d9_1 := g9 (hh 257 232 [0x171ff6d6e3e3e3e3,0x777df3e7cf87efdf,0x7befaeeff7d7c63f,0x2bbfef8c7fddf2bb,0x7616f7fdfe177efb,0x7c7efdf185bdfbf7,0xfa8c92be321f26e,0x2492e43ef5fd7f1f,0x49b5ae48725f24da,0x3e5f1123491a4da4,0x15fdebfaf5f292d9,0x58fe86b7b796c929,0x437be5f0d63dadb4,0x79de6ed585587c0f,0x5b42c77ddf6d0b0e,0x758251205bcf23a3,8265034]) (by decide +kernel)
def d9_2 := st 3 [0x3f06800bf00030bf,57345]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_2 : LevelN true tar 9 d9_2 := g9 (hh 188 237 [0x38fc83f1a8be907d,0x3c9e4eb13f9247d2,0x196c596a568a0138,0x6128ffc9c5ea48c6,0x5a13073be909f22,0x74839e318cb62cb5,0x4fe07fe49054493b,0x49f1bff027f23d3c,0x3fbfeff1cdbb5c1b,0x77e30b75b1d37fdf,0x47bff3fe3cfc3bbb,2743]) (by decide +kernel)
def d9_3 := st 3 [0x2f00040bf0003cbf,69633]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_3 : LevelN true tar 9 d9_3 := g9 (hh 220 243 [0x7c7ff1ff7fbefeff,0x379e7916f3cf3bef,0x79f0177ff06de795,0x771f443e1f4413e5,0x1d930ffba473e7d1,0x336a3d1e593a95f8,0x37e97ead6da44037,0x1e4447910c798f37,0x1b6606d98e83cf2,0x47c06063fc0c631f,0x71fbe3e4a3df81e1,0x7c632f7ef970e3ea,0x3036e9818f8d4318,0x2e15c74c71fe3ffa,0x14757fc752bfe15d,0x759ff975d4afc941,0x3ffc3fe4a38c7c1]) (by decide +kernel)
def d9_4 := st 3 [0x3f0004cbf09000bf,4145]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_4 : LevelN true tar 9 d9_4 := g9 (hh 167 248 [0x5783967c1c13e375,0x72fedf6f2fdfdebf,0x7ba1e8786dd5ebbd,0x7cbb7f9766dc3f93,0x49f9e773eff8fff7,0x1f070cf8dd52dc1d,0x75def7f7afebc1cd,0x6dc1ef3ff1188fc2,0x703be9b41cf3b520,0x12409012d03f9e4f,0x4e04080168133490,526778493]) (by decide +kernel)
def d9_5 := st 3 [0x105f8647f0081cbf,8]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_5 : LevelN true tar 9 d9_5 := g9 (hh 244 260 [0x7e3e1b4af49c7e4,0x69f8793f09f8907e,86493092099952682,0x7a6007e9c081002d,0x720e41c1c1c1c003,0x1c83830b41c1c920,0x412dca8fa57a7106,0x2e13870707072e03,0x3d1d307a73d214b7,0x7a3a03a0e0e480ee,0x40702005a1f4409c,0x61c1c03e803e81c1,0x66743107827efbf7,0x198e8cc3e8fe6087,0x50ede0fc3f3dcf79,0x773739cf9cf9dbcc,0x72e422133a1dcf03,0x78b5b7cfbff27e39,3977471974338]) (by decide +kernel)
def d9_6 := st 3 [0x3f00828bf00824bf,45065]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_6 : LevelN true tar 9 d9_6 := g9 (hh 199 283 [0x739cf9cf9ceefbbe,0x59e2b3cc082cc27e,0x5f90c070b3c05d1f,0x6773c0fc9c9f9ee7,0x4fe71cf2e42233b3,0x781bb785e2d6df3e,0x71f6ff9c3f3c16fc,0x2efff77ee5b70edf,0x5fdebfafe379ffef,0x4d6f6d0d6f2c6d1f,0x46b1df7af6d0f9a6,0x2c21129841e60fd9,0x16f3cdede883d01,0x7c890b160ac322d6,0x5dab0ab177df2f86,0x7e1d6163ac09e91]) (by decide +kernel)
def d9_7 := st 3 [0x3f00834bf00830bf,57353]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_7 : LevelN true tar 9 d9_7 := g9 (hh 157 294 [0x727589bd27e169fc,0x44ad1a924009c3c9,0x79b8c5916fff2791,0x224fd8b5a79e4904,0x73f9247a793f81d7,0x76bf5b101b8c5916,0x37e11398fffebc36,0x7fe7fc6e7bcfc382,0x7faf7feffe0d6f1e,20864038909]) (by decide +kernel)
def d9_8 := st 3 [0x7f00840bf0083cbf,208]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_8 : LevelN true tar 9 d9_8 := g9 (hh 204 302 [0x7c5b7151fcf3c0b7,0x755bc0b793f9fff3,0x20b3af3e8f71f443,0x51e2edfb27cfe120,0x8447e125987af57,0x5351e6a3c888f49d,0x791e8f2884229369,0x1164a23e97ead6fc,0x40cb3032cd10085a,0x54a9087cdbe347c6,0x51a31b7df35eed20,0x78fa8c9b6d2468d1,0xfe9bfbd78fa37f1,0x713dd1187c59c184,0x544f23513cafef5,170]) (by decide +kernel)
def d9_9 := st 3 [0x22012bc383f86c7f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_9 : LevelN true tar 9 d9_9 := g9 (hh 310 308 [0x57937c7c9e3e3ea3,0x99a0ff993c7debf,0x7af728b2482a4942,0x49e12d9f7afebc9b,0x29123491a4da4936,0x5ef8fdf552525252,0x3bf5ebbe177d577c,0xfdf1fbf7efdfbe5,0x7ae818f8fae81ddf,0x6610098ffb5b71f1,0x7ddf04acc215304a,0x5f18ffbbf7fdf18f,0x6ffbfeff0984efdf,0x318f8fa607fff7f,0x7a602dc63e3e31a6,0x5cf9e080cfffc7f,0x50c7c7c22b31f3c1,0x23f3e1cf7e27b9ee,0x44f09ee3de1f3df8,0x7dfabafc2553e01f,0x171f571f0f7c4f71,0x61ff13dc63e5efdf,1023]) (by decide +kernel)
def d9_10 := st 3 [0x7f0084cbf09004bf,232]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_10 : LevelN true tar 9 d9_10 := g9 (hh 230 315 [0x30814cedd5ebf57a,0x169825a610c9825a,0x3faf0fe71a7e0f42,0x7f6fb797edffc9fd,0x61259f9e7218db72,0x5d1dbdfe5dbfcbb,0x303bccaebffc2ebf,0x19e845e607798436,0x64febf84ce6f6ffe,0x383836e13a9fedff,0x29c4546a0c707070,0x60e0e0e5c0704b73,0x10720e4296eb84e1,0x63830b41c1c4bd07,0x6d511cd491a912f0,0x5102474741c1c901,0x7a07060381002d2f,60364813317]) (by decide +kernel)
def d9_11 := st 3 [9042125458536575]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_11 : LevelN true tar 9 d9_11 := g9 (hh 299 326 [0x46df1f46fe3e3ea3,0x20b4ed1c7debc7c6,0x2d73b2a746152036,0x7f7afbed3216bf69,0x51a30b235274a31a,0x1f1f1aa936da48d1,0x3f7ef971ff6d6e3e,0xc7fddf680165368,0x7ddf55dfbe177fdf,0x5fbed5ddfed5f18f,0x6fdff7fdfbfeff2b,0x5df1fbf7c616f7ef,0x3e3ea324af8c87c9,0x24924b90fbd7f5fc,0x5249b5ae4df24125,0x62c82d1123491a4d,0x249292ad7e4f5fd7,5705]) (by decide +kernel)
def d9_12 := st 3 [0x3f01020bf0101cbf,36881]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_12 : LevelN true tar 9 d9_12 := g9 (hh 190 332 [0x6f27ee9c2d3f8fa4,0x30b4cd028d35b4fd,0x225e0b40a5ce0522,0x3fcc00ff38124092,0x7768c39cce70fa00,0x3a3c91ce9fbefdc3,0x73c2e773ce0fdddc,0x3c2bad6dce09fcdc,0x141d0e7ce76f39bb,0x3ce3a09d7fe4ee73,0x65712e1bb839c4fe,0x777376f0aeb5b739,0x59e73e73bd79cf86,0x59efdc1e39d3f73a,0x59e09fc73a4ee]) (by decide +kernel)
def d9_13 := st 3 [0x3f05808bf01028bf,57361]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_13 : LevelN true tar 9 d9_13 := g9 (hh 143 340 [0x77705b8fb7f876ff,0x7debfaf7772c5bce,0x2d2c35ff836eeffb,0x7b79ab5b69a0a04d,0x735bcd34ddab0ad6,0x3829936b6858efbb,0xeb04ea40b79e474,0x5067d37fc3f0eb0b,0x616ed7fe3d36e370,0x3fd51e7e1ddebdf8,359585790]) (by decide +kernel)
def d9_14 := st 3 [0x3f08808af01040bf,73745]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_14 : LevelN true tar 9 d9_14 := g9 (hh 211 344 [0x7d1ee3e887cb61a0,0x11fb8c07fdd23abc,0xa14d5a8f3527442,0x4d376fd2b56b6d34,0x5101e791e44351e6,0x431f18f820260809,0x3af7f7863eba18fa,0x3e5c38fab8fdf1f2,0x40c63e31f1f197bf,0x2638ff1ffd3016e9,0x275cfc14d9ea83f7,0xfc2a73e1aa3f274,0x4fdcfc1f9f89d7d5,0x7fc9d718f856a7f,0x75fd78dc289352b7,0x75ff2fedf6f2fdfd,0x318059cd7a06dd5,0x9b70fe4fdcbd]) (by decide +kernel)
def d9_15 := st 3 [0x3f01818bf0104cbf,12345]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_15 : LevelN true tar 9 d9_15 := g9 (hh 173 352 [0x5ff1ffeff2edfe5d,0x59abdbb8c79e7757,0x6bfefef5fd78dc28,94461420799598469,0x53cf06dc2bd3ff7a,0x23c419d64a501699,0x77afde906c1b1a92,0x1f05a00da762322f,0x7ac93f902005a762,0x6bf7a41b06cde93a,0x25a2c4bc1699a3fb,17729719788094]) (by decide +kernel)
def d9_16 := st 3 [0x145f80c125f8847f,24]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_16 : LevelN true tar 9 d9_16 := g9 (hh 180 358 [0x7248388d97068d1c,0x2831aef0c718b228,0x6daf9de6d69de80b,0x158c26db491a3468,0x60cb02c8d1abbcef,0x437a591aef2b0662,0x436620366d527791,0x10b0cc6cef2928d4,0x567bd5ef7b20ae4b,0x67abc6cef2da8d6c,2065902498]) (by decide +kernel)
def d9_17 := st 3 [0x60d2fc463f8887f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_17 : LevelN true tar 9 d9_17 := g9 (hh 233 361 [0x4720e4b8383830b4,0x1a937863830b41c1,0x705a3a3a4915022a,0x63353786b831c8e8,0x450631c1c01b5072,0x68335379a8435cb1,0x618707bc38d4182,0x5072e0e0e0e0e0c3,0x6f4b186381151537,0x861c1c1c1cb8f86,0x1c18e418da14b1ae,0x5a6f4182d0706168,0x5e9bdbd20d02d130,0x4383de1c08305a0d,0x6f306f4707061861,0x5251a90d9ef662b1,0xab322c1b3bc]) (by decide +kernel)
def d9_18 := st 3 [0x3f0183cbf0700cbf,12417]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_18 : LevelN true tar 9 d9_18 := g9 (hh 150 365 [0x649f7a1c06fc67b7,0x6f4add5ec1bf1940,0x5ff7ddeffdffc06d,0x7e83fac52b77bc7d,0x6ebf7bfb78df7fc8,0x757b76767f167f1a,0x23521b3c2cef0ca3,0x568acdaa43677949,0x82a5166285b26]) (by decide +kernel)
def d9_19 := st 3 [0x8062fc4a3f8907f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_19 : LevelN true tar 9 d9_19 := g9 (hh 286 370 [0x6321f27afe3e3ea3,0x45326fd8fbd7db77,0x2482a486c8592685,0x7bd792d70e4f5e76,0x14949b49b49e16f9,0x2a9123491a492929,0xdf06d536937c6df,0x5b46db6db6dad37c,0x7afebf8f8fa8eed1,0x590b2cd0b1cc6fbe,0x350b8cdf7debfaf8,0x39e7af48ab6b6b6b,0xe7694a2494a02d0,0x71a900a7bf2793f8,0x920480168125f97,0x20681a2049271248,0x23e92409330d03]) (by decide +kernel)
def d9_20 := st 3 [0x3f02020bf0201cbf,16457]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_20 : LevelN true tar 9 d9_20 := g9 (hh 216 382 [0x4fc27924af49c7e4,0x20497e5f8124fcbc,0x2205da25e9225e0b,0x12409334d1344d13,0x309f8c3efaf0cc7d,0x3fef9d07479205fa,0x3d0d9af35f6fd85b,0x7429d0ca0e819944,0x78f41799ab6be3a0,0x5dbb8b6d0b77fe4,0x576dbc05b6e6bbbb,0x673ab3d1e89e3724,0x413f56d2fafa5b3,0x54df5949cbebfbbf,0x42edcdae9fc8f417,3220009570485]) (by decide +kernel)
def d9_21 := st 3 [0x185f810165f8987f,32]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_21 : LevelN true tar 9 d9_21 := g9 (hh 263 394 [0x24839072141c1c1c,0xd4bb92e0c2d072e,0x49b825db502ff381,0x709c383838397030,0x2e3d4902f73852ee,0x50707240c2cdd1ea,0x702585a5c092eee3,0xda072e5ddd8e580,0x637af6d032ac6d0b,0x27015b77961606b1,0x2de78da18c9c0bf,0x56163b6dddc8176d,0x602dbf77d0b0bfef,0x7c2d07df5e8ddb6a,0x71a885cf7e4f27b9,0x4563245924092fb7,0x4644b97249ff93b1,39524369]) (by decide +kernel)
def d9_22 := st 3 [0x7f02040bf02034bf,312]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_22 : LevelN true tar 9 d9_22 := g9 (hh 222 407 [0x4563245909f39324,0x692e793f97ff6216,0x25b18c6e585a7f23,0x3ff84855e18b8f91,0x8f0a8b29397d7f7,0x456d2fafa5444791,0xf5db5e78da18d9c,0xc2d2edb7e9b42d7,0x6839639072141c1c,0x248a81151a92e0c2,0x55cbb92e382d1d2e,0x4a0e0e0e0e5db501,0x4bb0b4b8d426ae5d,0x3972eeec72c071ab,0]) (by decide +kernel)
def d9_23 := st 3 [0x523f81022578a07f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_23 : LevelN true tar 9 d9_23 := g9 (hh 321 411 [0x7e7071e850631c1c,0x6012eeee0454540b,0xf0e0e0e0e5c0c9c,0x1e839247a14bbb85,0x2e0c2d072c639072,0x40c4cc2d3c62585a,0x2e5d85a5c0c84e4b,0xe5cbbbb1cb01c8f,0x71f1f4c0c7c7d303,0x6fd8f8ffe98fefdf,0xc0ce3d05f2765ef,0x77fdf08f5fddf8f4,0xfeefaaefdf0c74e,0x6efdf0cd4eeffbe0,0xbbf7ffbe3be19e9,0x5fbe016e177efdf9,0x30936f937c6ddf57,0x3e1939b7da6d5368,0x76db6db68db46ddb,0x7ef5f7d1bf8f8fa8,0xf35b50c14d0becd,0x5ebf865a6b7d2c86,0x36d6db434531dabf,179]) (by decide +kernel)
def d9_24 := st 3 [0x2c1fc563f8a87f]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_24 : LevelN true tar 9 d9_24 := g9 (hh 310 420 [0x21016a11236e0d1c,0x2468d1a36d041b5a,0x2294920e236136da,0x1e85631f3a18e316,0xb09612a4a346a82,0x20c6d0ec8d415833,0x2d07087072e0e0e,0x540d2ce2a00da0e1,9311228212756612,0x5c22831483839082,0x2838383839641006,0x8887080708ae58c,0x51a839707070a0e1,0x5935006b845022a2,0x22b963141c1c1c1c,0x3841683843906368,0x5082d1d082d1740c,0x4520e0e426a03523,0xe11110e100e1141,20]) (by decide +kernel)
def d9_25 := st 3 [0xe5f8180a5f8b47f,40]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_25 : LevelN true tar 9 d9_25 := g9 (hh 213 438 [0x5b6f9746fe3e3ea3,0x21b20837efbd7971,0x4bf5e76490d3cd52,0x225fdebcbb486be6,0x48d246924a924a4a,0xa21214645526db4,0x5a6681b69a5a352,0x7f5eb25289279e3e,0x1fd20464499c3c7a,0x4260696720484c81,0x6d68fef5fd7ac93f,0x17a48f82d3340dbc,264369]) (by decide +kernel)
def d9_26 := st 3 [0x3f02828bf02820bf,45097]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_26 : LevelN true tar 9 d9_26 := g9 (hh 110 446 [0x467a4a1a79ae6525,0x51357856dacc774a,0x7ca8cb65c86ae686,0x3deaf7be6b21ba9a,0x6f67bd9723059ef6,0x1b4a1ad986b26366,0x29286be6a4364369,0x756059de5ea30d90,1369]) (by decide +kernel)
def d9_27 := st 3 [0x3f07014bf02830bf,20601]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_27 : LevelN true tar 9 d9_27 := g9 (hh 124 447 [0x678598f495a50525,0xa1ae9c1b3125412,0x371bfe1662b1ecb5,0x4225bae87b71b8dc,0x742dd5ec51e8ef43,0x3d6285bad8fff7bd,0x2b36f3cf3c1b75fd,16231]) (by decide +kernel)
def d9_28 := st 3 [0x3d17018bf08814af,24633]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_28 : LevelN true tar 9 d9_28 := g9 (hh 212 451 [0x3224353349524ddf,0x2493686d664486c6,0x1f1f51912092a49b,0x58fdf247d531fafe,0x7f5f16437b343773,0x3522a92a48c97f7a,0x727f03c8f96d073c,0x2660b409012d03f9,0x4c010338102005a0,0x5c7107c701680081,0x3a03a71389203823,0xb40414e22f1da04,0x538e240414e020a6,0x51a8d46a34168d46,0x117b89c0711a8d05,121569813232]) (by decide +kernel)
def d9_29 := st 3 [0x603f8bc7f17818bf,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_29 : LevelN true tar 9 d9_29 := g9 (hh 249 469 [0xfa4680dd30e24da,0x3334c69a8a10d47d,0x5a695a04215abccd,0x3b8088e0ec3821c,0x51a920400404407a,0x40000452a0476246,0x680dd307ccda0850,0x374fb1990b04dcc,0x69a10a10307c8d7c,0x1421421690374c2e,0x534766d085484284,0x6af32990f0d66695,0x217b0ad34ad0210a,0x26db491aa548c2c8,0x4cc34be83471a0b2,0x491aa548d086969a,0x660b45804d3685b4,0x11663105a4e31645,0x1ec2f6158d31634b,59]) (by decide +kernel)
def d9_30 := st 3 [0x643f8c80c5f8c47f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_30 : LevelN true tar 9 d9_30 := g9 (hh 256 481 [0x48a4168b097d0709,0x4936b450282528c5,0x4598c224692a49b4,0x31d925256131612c,0x53499a8fa3e938dc,0x26a76937ed07567d,0x69a4c41e19b417e3,0x1c99c00e4c981334,0x30351a92709a3a00,0xed4f3020e60839a,0x5c6e371a454540cc,0x77df70dccffb6b71,0x7eeeefb4993343f7,0x535dddff69afa64d,0x4dfddfb2bbf7f2f5,0x2efdfe2eeff6afb4,0x3f7effbfefdff7f9,0x2efabdfbe30b7bf]) (by decide +kernel)
def d9_31 := st 3 [0x683f818685f8cc7f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_31 : LevelN true tar 9 d9_31 := g9 (hh 265 489 [0x5ab94f5c7def8fdf,0x3e3f7d5efdfbf7ef,0x3b9e4922de79e797,0x49fcbf73fbbf27f7,0x203e3b7bfeffbfe7,0x7eb683c33a50f820,0x51a6a3b89fd21e9d,0x5a92295330772619,0x474d48d025e61c59,0x40f0cc99f4ad1292,0x70e87403a5a6969a,0x21263a093f9c1fc,0x3e22246322241093,0x89b22474936935e,0x448d254936924dbc,0x12f307d4da1d28e8,0x177993f4bf44a4d0,0x123a525b23a5a248,0x25255a2227e95a25,2921106]) (by decide +kernel)
def d9_32 := st 3 [0x3f04818bd03020bd,45105]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_32 : LevelN true tar 9 d9_32 := g9 (hh 271 496 [0x1d23b199ceccecce,0x381e9c199ceb703d,0x771c3b8e1dc71c66,0x4071a7bce0ccecc0,0x4e7e807dcdcede7e,0x7a38e38e33763b19,0x38706ea6fd01799b,0x7b199c1d69f62ddc,0x76eb0f14ddc3b875,0x61dc3b33bb0e0f6c,0x1b8e38ec71c0381d,0x73771c71c7633763,0x40669839c0669871,0x67fce0334c1f9373,0x38e38e3f80cd30b0,0xe77f019a617a9ff,0x38743d3add9781b6,0x70ee1dfce0ec4ddc,0x7fadd61e49878e6e,0xe87a700039c1ee9,0x1c3bf83e33707f38,0x1dc3bf9c0e0b70ee,0x5c71c071c7f381dc,0x6b8e38e3fbfbfbf,0x47d1f340fd9b5bcb,0x56b3666ad6d421a,0x223bb010b4d2ddab,0x7f26101101e81dc0,0x91a0ccd668d4080,580190779]) (by decide +kernel)
def d9_33 := st 3 [0x2f03040bf07018bf,69681]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_33 : LevelN true tar 9 d9_33 := g9 (hh 249 517 [0x34d266a3e8fb8dc6,0x17e5da4dfb41de9f,0x4d334d266930e81a,0xe4c1fd9a64c1f3,0x19a1004f84d1d1b6,0x166981061a08d469,0x33080a79810b304,0x250f820407d22a2a,0x713fa43d3bf93341,0x2661024c3334830e,0xe9a6a3c886a48a5,0x169a5bb7e95ab5b5,0x4fefe1d0e83e931d,0xd30434c740d4418,0x78cf0c3973de3f02,0x20333f70a57033f6,0x4f66ec76331f8cf0,0x6782f9333c00a501,0x252b80e94f80ddcc,0x6bcdd83f763b1799,0x67991f8014a5280f,0x1c29441ef9d9fac3,0x6c71c2b85283a53e,0x20ff4f8502b85295,0x23f663f763370ae1,0x20f99f841133f029,0x1d8cdd8ec66e38e0,328320]) (by decide +kernel)
def d9_34 := st 3 [0x3f0304cbf09018bf,217145]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_34 : LevelN true tar 9 d9_34 := g9 (hh 219 539 [0xc0989f0e64c65e8,0x1029af443d0f75e8,0x23e1a0685e804c4c,0x5ebfaf5cc074e71f,0x1105b2d0ed4c8a3f,0x687bb1d843a73879,0x47f4740fe77f7f43,0x6c66ec7602080a73,0x332a2a087a7d80cd,0x43945f0d120d0fb3,0x78cddfd73907726d,0x4e0812611dc4fe81,0x5e8cd9a2953b021e,0x5e8181333e1cd98d,0x4cccaeb7a31188f,0x5cc07526340d1bd0,0x10ea4f10bfbd7f5e,0xec7f7f62311d8ec,0x7a79bb1d810c4f1,0x7d241f897a4ec661,0x63b4fc3c9f84f248,0x681002d02663b44b,0x8798021e7002]) (by decide +kernel)
def d9_35 := st 3 [0x7f1b81cbf038d8bf,440]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_35 : LevelN true tar 9 d9_35 := g9 (hh 189 553 [0x6811f4983d248fa4,0x41f90204e248124c,0x7eef27ee9e4912f4,0xcd1439d32b400b4,0x21688462cb920333,0x5902005a6623a2d1,0x38f91afa45cc168,0x4c439d3882d6718b,0x52a730b2fcb9865f,0x153733199061d9b5,0x8ba610b018b388d,0xd52a4616730b985,1428609865]) (by decide +kernel)
def d9_36 := st 3 [0x725f8e07f038e0bf,56]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_36 : LevelN true tar 9 d9_36 := g9 (hh 195 564 [0x667381ce7d23adce,0x8866e0703a39524,0x1b1ca0f4e7019e6e,0x2e04215d98cd045d,0x731a307c84661cae,0x3a6e6cce0805f019,0x5b692354a91b9811,0x67019e683ce72b89,0x7985fa684284665c,0x5cf6421720f4e40c,0x10b9855c0842bb32,0x73e7408e75b9c764,0x2667039339c0e725,0x42229ba4e239c0a7,0x71292c3d39c06f9b,0x3a072b898e009f4a,0]) (by decide +kernel)
def d9_37 := st 3 [0x743f8e80e5f8e47f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_37 : LevelN true tar 9 d9_37 := g9 (hh 217 578 [0x226bcf888918c889,0x144936924da98887,0x2cdce57112319248,0x7a5fa252701be610,0x13d91d2e61e9c913,0x3b24a4a913f4ae25,0x1e4fc46f39c2d3f8,0x42925f8240988fe7,0x6791d248126681f6,0x1241fbf7df4dbcf3,0x1e92ffa7afc9fdcf,0x7df9e4fe5f297efd,0x6f7fdffc4bf7ca05,0x6fdf185bdfbf7ec2,192427]) (by decide +kernel)
def d9_38 := st 3 [0xe5f8ec7f038ecbf,480]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_38 : LevelN true tar 9 d9_38 := g9 (hh 168 582 [0x3a7381ce7d2389ce,0x6fdd2472a667038,0x3937ee117cfb9ce7,0x74c0e739c012fc77,0x5de5e4d76fbdf1fb,0x7df57bf7efdfbe3a,0x3a2dc6eee3775df1,0x77fdf726feefb9ce,0x3feffbfefb937f77,0x257228746636876f,0x49331244e4264591,0x1c1699a04da285a0,32]) (by decide +kernel)
def d9_39 := st 3 [0x185f82c0e5f8f07f,56]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_39 : LevelN true tar 9 d9_39 := g9 (hh 213 589 [0x48a44be838485a2c,0x490a1887467128c5,0x4250a1492c921436,0x6930098b09613738,0x25224692a49b4926,0x69ade5858de3b24a,0x176e91711194d96a,0x6ac2ac7122042e53,0xfa3e0a64c20f36e,0x447411a4c1cd2b5,0x662400cd9b34cd38,0x5699a400008a5408,0x351b40090006d021,0x19a491648dc62c8b,78608]) (by decide +kernel)
def d9_40 := st 3 [0x3f0701cbf0681cbf,28793]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_40 : LevelN true tar 9 d9_40 := g9 (hh 148 602 [0x51b8c5916d69e3b4,0x10741699a04922a5,0x7a64cd3437e34090,0xba64df88ea62339,0x6bf089c24d994f7e,0x193351f47dc2697d,0x1f09a3a091a60e69,0x16e7132612ccc49f,0x1c269804bd31d041,0x5033094a7980e130,0x26680d68144922a2,0x3c9fba70b4fe260b,0x2000da09426169f9]) (by decide +kernel)
def d9_41 := st 3 [0x3f0881caf0801cbf,73785]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_41 : LevelN true tar 9 d9_41 := g9 (hh 249 612 [0x8f132eddc0ea12e,0x5fab5b569a8f2211,0x407c4cb122cee3f4,0x704e20e9c979f040,0x498664c25e988f26,0x4e34ad4914a9984a,0x7198e804c53825e,0x631134f7a28038cc,0x74a7c6f4503116c,0x46633198bcca52b8,0x33005294a00bcd9,0x49d892a762439909,0x85ce28e14ae0849,0x19b3198cc14d9c50,0x2030338a0014a08a,0x14a5074a7c06f671,0x2b857016570ae385,0x2e4c14a0cd98cc66,0x409a662639897e62,0x6633663319b8e3,76912781016798218,0x7debfaf5ec074e63,0x3d0f114b5d6c2273,0x6011130864c11138,0x1d39c7d1f4d13418,0x82529c8e8e8794,0x779e603366336633,55190033668]) (by decide +kernel)
def d9_42 := st 3 [0x3f040f4bf0384cbf,33153]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_42 : LevelN true tar 9 d9_42 := g9 (hh 154 632 [0x24d0faddca373939,0x412a4c23a473e9a2,0xd9b3452a6604ef3,0x3a93181133fc4513,0x44621fdebfaf5ec0,0x798226610d982267,0x18850ea4e689a029,0x1e6cc6604e73c466,0x779732f9731984ef,0x2e67c8fad97cae5c,0x421acb9572d98b9,97118037685402781,0x6cb5173395ccc415,19708274]) (by decide +kernel)
def d9_43 := st 3 [0x7e3f820705f8f87f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_43 : LevelN true tar 9 d9_43 := g9 (hh 240 635 [0x9a984626e766cce,0x330dcfb30f33e738,0x22eb75ba8bacd9b3,0x19dba04d4c3073dd,0x599d99d99ce0f84f,0x6ccecca75b94e919,0x1d99d99d99d99d99,0x74ecd99d9b33b304,0x566b76e9c0e8ba76,0x7329cacc375e6e1c,0x25b662cd6ebcc4e1,0x7c9d0b4bbadd6eb7,0x4ce64b32fcae7b0a,0x65cb96ce67399cab,0x249071f41c682d12,0x1016d39ba0b4cd33,0xe99a46a2a668a97,0x1ab8d3523a382d1d,0x28a80a6a0e5b4a9c,0x666a13572da2831b,0x366cd1a8d05a34d4,60831584934310]) (by decide +kernel)
def d9_44 := st 3 [0x23f9007f04100bf,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_44 : LevelN true tar 9 d9_44 := g9 (hh 224 637 [0xf2b9736af93a1b5,0x18ecb972b99cc566,0x78891912d972e257,0x249225a224089bb5,0x732187395c448d25,0x66edfa5fab5b702d,0x6db6b6710b90f8cd,0x6c9292b76fd2bad6,0x7f7afebf8dc6ea31,0x196ce6730dbf7df2,0x6f5fd7936db996d7,0x56d6d41bf7da41f7,0x5b68c2cdb6db6dad,95913]) (by decide +kernel)
def d9_45 := st 3 [0x63f9087f04108bf,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_45 : LevelN true tar 9 d9_45 := g9 (hh 232 640 [0x6215cb9257cee925,0x32da5972e5467959,0x2b5f7b47ed6cb976,0x5b54db76b57685da,0x75fd7f1bbbabaed1,0x3fbd7f5f165cb9fd,0x26e799731d9b5b5,0x56c2a1304dcc2353,0x744d789f10c8644d,0x1cc87ca799bb7e97,0x324c82ccddb61673,0x220226d6dbccda41,0x24da4d85bf4bf44b,0x24a924949494949b,2789667]) (by decide +kernel)
def d9_46 := st 3 [0x3f06820bf04028bd,57409]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_46 : LevelN true tar 9 d9_46 := g9 (hh 212 643 [0x5fde7b7edb6466b5,0x4f6ec2cddadb683d,0x732db6166f85cb91,0x7ebdfdebfafe3775,0x5774c4b36b6afef5,0x5cb662e494173292,0x33b2e4178557c742,0x4dafc6fc60b2e5b3,0x1937b4cd08ea627b,0xa0a760939fbf77d,0x6186cd79afb7ec2d,0x769ba60f9cce8bb7,0x5ab6b978b6d0b77f,402501196310]) (by decide +kernel)
def d9_47 := st 3 [0x3f08020bf0403cbf,278601]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_47 : LevelN true tar 9 d9_47 := g9 (hh 201 648 [0x33a2c1bbbf99d76f,0x5da0ddabadeddf7d,0x674fc6fdd77c2de6,0x1c33affbeea7bc91,0x3292ddaeb57ff277,0x69dd2b1e7749282e,0x140e852544fd34b2,0x135b3682bc2aca1f,0x482cb92c87d26827,0x75f4ae72b9c4f7c4,0x5f9178411f3e2fd7,0x11e83eb36d749cbe,0x70bc5adb82cf3a7f,141037]) (by decide +kernel)
def d9_48 := st 3 [0x7f22824bf04828bd,552]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_48 : LevelN true tar 9 d9_48 := g9 (hh 242 655 [0x6ed2c83dbe32b5ef,0x12fef5fd7f1bb92e,0x6f5fd7d90d9b6d49,0x98a3664766d6d5f,0x244b89cfacf3880d,0x12624c16269c4e22,0x6d3739ce0fbcdce2,0x56c6c9113b873687,0x1c9933889bb78575,0x3183e7380d13a187,0x44c2cf321b9f01a2,0x62264993264c406,0x7330fc4d33880d13,0x65e04ce4ce4ce707,0x4e272624ca75b94e,0x38002c4e4c499c9,0x3222726224ce4ce2,0x194e5261bac81c01,0x8131115bad3110d,2527993809299]) (by decide +kernel)
def d9_49 := st 3 [0xe3f9187f04918bf,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_49 : LevelN true tar 9 d9_49 := g9 (hh 268 665 [0x7376e4c4e7ceb3ce,0x4ddbc2bad6d5dc2,0x41b12e28b8a022a7,0x239c1fa9b9d242fa,0xfa0e0e350895611,0x1ab84529e8a8a97,0x6d141c54541cb26a,0x2d01153847684572,0x14a7a46a40454e10,0x4d406a47420b474,0x4f420a7a1146882d,0x387961e29f50888a,0x58c0276611e98276,0x7a5fa227c8d22b5b,0xf30f21fb9c3cddb,0x31b36daa4961e526,0x44d22969a456b6db,0x12525225bb7e97e8,0x136da48d254924a9,85]) (by decide +kernel)
def d9_50 := st 3 [0x3f04830bf05824bf,57417]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_50 : LevelN true tar 9 d9_50 := g9 (hh 157 668 [0x494d56cf2be77961,0x6c8a6a6d28a4e62,0x7931b20a4a2969a9,0x3b36a92af0aa0a87,0x2c92b4a0a4af9b3d,0x6e0b3bd125412cd8,0x122b2e5b2d4514a4,0x62fecf5dbee3720b,0x56565c937f77da24,0x53b717f6983fb3a7,0x42d6ada4bc5b687d,393067574]) (by decide +kernel)
def d9_51 := st 3 [0x3f08824af0483cbf,294993]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_51 : LevelN true tar 9 d9_51 := g9 (hh 188 672 [0x5bdbbe98adf5d9eb,0x7f1b95df0b76b6ae,0x6749cbebfbbf09d3,0x3c43226ed2b567f1,0x5e823f377ae17827,0x200a0ef56b61539b,0x4c8914c4c89bb5bb,0x41254936924da29b,0x24b3c3c21fe9f044,0x25bb4142d6c9b6d,0x72b7dbea0a492a4f,0x7b232e4b3dacf7ab,3]) (by decide +kernel)
def d9_52 := st 3 [0x145f9247f24828bf,592]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_52 : LevelN true tar 9 d9_52 := g9 (hh 146 679 [0x72d9695bb6ed56db,0x4137395d967bd9ea,0x39f235f39c0b8984,0x3a73768e94756b63,0x5eca92548e9474e4,0x2dddda3a575adddd,0x6d246a95236d041b,0x4d58d9d91d282936,0x5dacddadc474a28f,392678801]) (by decide +kernel)
def d9_53 := st 3 [0x160a2fc963f9287f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_53 : LevelN true tar 9 d9_53 := g9 (hh 245 682 [0x2dc920d7d071a62c,0x5452142a496e3164,0x1b22839a142a1445,0x241b6ee050a8a3e6,0x4db692354a91b6b,0x10a1415b976c596b,0xdbfd7f1b8dd463b,0x35c43887f7afbef9,0x7af3b3692a6d710b,0x2fef5f7da454f36f,0x5adb6b6da188b5bb,0x6db55b6db6d1b6a9,0x5b5153cd6cacdb6a,0x2b3d5b5b3d461b20,1]) (by decide +kernel)
def d9_54 := st 3 [0x3f06828bf06028bf,65617]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_54 : LevelN true tar 9 d9_54 := g9 (hh 88 686 [0x66d8ac6da5b505b5,0x59056d2cf0b233de,0x336c1d0598d859b3,0xa0acdad9ef646ef,0x1d0ca1e2cdb6adb6,770869527967]) (by decide +kernel)
def d9_55 := st 3 [0x3f2602cbf08828af,45673]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_55 : LevelN true tar 9 d9_55 := g9 (hh 196 689 [0x54cdbe56ef37c6df,0x5593bb6d155cdbe2,0x576836a9b645db68,0x7a1d43f5fc6e3751,0x54db6366db578787,0x36adbc5afef5fd7d,0x165606f768779b50,0x2a23036779de7ab1,0x5b5721a0558db2f9,0x376ac2ac3ededeb5,0xda1de1bf7976858,0x2de790206d0b0b0b,0xfc3ac2c75827520,0]) (by decide +kernel)
def d9_56 := st 3 [0x705f9387f05938bf,88]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_56 : LevelN true tar 9 d9_56 := g9 (hh 179 698 [0x515b4d41173585de,0x5449d34b2a2b36b4,0x732ae0b22399a842,0x1cae1b9f235f3aac,0x665cce045cc24537,0x5411730c7cd08508,0x2a6dd21e1c102399,0x491aa548db5a421b,0xa88d26e085c4db6,0xa766a10842bd842,0x55c0842bb32b8215,0x4caef2b0964217b0,0x33cceca9446535cd,0x399aa1ff98ade6a0,376527617295684]) (by decide +kernel)
def d9_57 := st 3 [0x3f05834bf05830b7,57433]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_57 : LevelN true tar 9 d9_57 := g9 (hh 170 699 [0x1b2390d2d3515631,0x11413d30b458d2b4,0x69a8b318827a718b,0x79626cb501a62c90,0x336366ed2cc5150e,0x6371b8d565a6d583,0x7cd1004d62ef7b8d,0x9847534c2ba9a24,0xaee6b5ec22db42c,0x5adab56fdad75fff,0x11930464f85b6c81,0x5f645c8bbf7c2c38,25759788133883]) (by decide +kernel)
def d9_58 := st 3 [0x3b0583cbf0702cbb,45177]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_58 : LevelN true tar 9 d9_58 := g9 (hh 214 705 [0x7f7f7afea375fd46,0x28aee76dbdbbbb3f,0x166dbeddf6d6db5b,0x36df645c8bb6d6c0,0x2def5ac5ddf7bd5,0x5c6bb585b22bb5b5,0x51c89426b5c6e371,0x2d5fb7afffb4cf23,0x7be09f9827e7eee4,0x5e5777d6fda85bdf,0x3d7f51bafea35dfe,0x56d2cdadab57b67f,2742]) (by decide +kernel)
def d9_59 := st 3 [0x7f0593cbf05840bf,632]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_59 : LevelN true tar 9 d9_59 := g9 (hh 200 707 [0x2b7616768de50585,0xd990a4b6b6b2150,0x59695b5495510b1e,0x540e537796141528,0x5b90c85523b22b89,0x39b22c19a2bf9b6d,0x1d7350394c9507b3,0x6607298492607298,0x7a25f10c89b5b0aa,0x946688066ddbf4b,0x136b6764905490d9,0x5fa5fab6eee41482,0x136936937762c09d,0x24692a4925252525,2724]) (by decide +kernel)
def d9_60 := st 3 [0x225f9407f2802cbf,89]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_60 : LevelN true tar 9 d9_60 := g9 (hh 167 712 [0x85501b2b0bbdd46,0x48afa67649257ab6,0x5186c92b6a2c698d,0x5f77f7afebf8dc6e,0x322529a20298fdb6,0x2febf8b536da1613,0x5adadb6b6b656fef,0x4db776a9b6d1859b,0x28c3648acddadd8d,0x2dd59b6deadaaf]) (by decide +kernel)
def d9_61 := st 3 [0x243f82ca45f9447f,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_61 : LevelN true tar 9 d9_61 := g9 (hh 223 716 [0x6f836a9b5f37c6df,0x354db6db6da4df90,0x7f5fc6e3751aed1b,0x1644a73440737f7a,0x6d458b37df7afebe,0x237941606cdadada,0x366d458935bb0b3b,0x3549545733503a4c,0x18c889165cd52ab3,0x3b049524d79f1112,0x7499123495249137,0x92cc0e930764d40,0x7d2fd5adb8c01d26,0x71644a93440936ed,0x1495bbbb7e97ead6,11684425]) (by decide +kernel)
def d9_62 := st 3 [0x7f2a030bf29830bf,672]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_62 : LevelN true tar 9 d9_62 := g9 (hh 198 719 [0x627f248fa483eb51,0x1649140270f2793a,0x276e31645b0b4592,0x255a552c6304f7fe,0x2cc62c580a82598b,0x38f91afa05981664,0x5dce31645cc168b0,0x6d69e229b8d34a0,0x6d246a95236d0873,0x3398730ad316a136,0x30b9856031666589,3790]) (by decide +kernel)
def d9_63 := st 3 [0x184f958185f9547f,688]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_63 : LevelN true tar 9 d9_63 := g9 (hh 206 725 [0x6e024a925f424709,0x493c448d2549244d,0x598c6e31645b0b45,0x125256e5db165ac8,0x16d5a3b3c2c8cf4b,0x4b6d6dacdc5b8928,0x3e71a5fb36cb6d6d,0x481a66b4e2f46916,0x5a65434ddc1694d6,0x3c2d69b4ad0b4ad0,0xc6e31645b0b4592,0x176c596d5b4dc8b3,32528495100599]) (by decide +kernel)
def d9_64 := st 3 [0x571fcac2f9587f]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_64 : LevelN true tar 9 d9_64 := g9 (hh 258 727 [0xbcf5fd7f1b8dd46,0x6dfbef90e04dbf7f,0x3453f35b22559ad0,0x7af536da081a66db,0x4dfbed20dfbed3d7,0x5b6db6db6db6d6d4,0x26db46ad0db6ad0d,0x6cf1780d33c5ebb5,0x545b58bc1269b40e,0x79685a1685a2e544,0x4256981a66d05de2,0x5a1685a2e544a8b6,0x5a95160699dd82d0,0x362776d2d0d2d0d5,0x776b42d172a168b1,0x7ded1fb568bb5a2e,0x5536dda5701b54da,0x7aff3ceb168bb46d,0x77afebe2cc63fbd7,993441455]) (by decide +kernel)
def d9_65 := st 3 [0x7f2c0309f2c030bf,704]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_65 : LevelN true tar 9 d9_65 := g9 (hh 267 732 [0x4daad8593611684d,0x77818b4a2d69a90d,0x65b6a4d64d88a2f4,0x4e34bf65a602d2b4,0x6901e5a4d88d22d1,0x1b4c9e692282d39a,0x169046cd695a05ad,0x10360231482d167d,0x524d134948b31916,0x49e1b3162d416ecd,0x4d03ba6a6c2ac9e5,0x643226d6da3605f,0x1d93f4bf44d789f1,0x112bcd689362c329,0x501e482c920a921b,0x3457776dad922af9,0x5616164fd2b44c82,0x12494949b49b49b6,0x5249123495249249,163487]) (by decide +kernel)
def d9_66 := st 3 [0x185d838185f9605f,112]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_66 : LevelN true tar 9 d9_66 := g9 (hh 214 739 [0x13681df3360078d8,0x223624f1346c04a,0x51b008d9fd101b00,0x52789a12c4c079af,0x3c03df44003c4527,0x62e199135278be80,0x408d9b45279a1714,0x77d149e93c162fa6,0x133437e37d17d149,0x20504fdb5f8b526d,0x2b2170cedaf7eefb,0x9666b52e6f71b8c,0x5dcd6bcbf5b685b9,0x6d0b5ab7e33aff62,0x58aee616467b2318,0x2e29d8b766b6d859,0x7efef5fd7f51acac,0x56db5b5b7b76f67f,6612390103210989]) (by decide +kernel)
def d9_67 := st 3 [0x3f08030bf0603cbb,364649]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_67 : LevelN true tar 9 d9_67 := g9 (hh 163 744 [0x37e285bdb7e43571,0x50598f6eff5f77db,0x7d7f596d2db6166d,0x86d6cdadd59fdeb,0x2a2d89a59b0b31e5,0x66ec2c8bd6f28452,0x484f84c902cc549e,0x177d27ec42d16455,0x5916e7e16853c9fc,2176792]) (by decide +kernel)
def d9_68 := st 3 [0x1e5d9687f06968bf,104]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_68 : LevelN true tar 9 d9_68 := g9 (hh 184 745 [0x292b24d98c50598c,0x35f40b316cc1b309,0x569e229b844be470,0xd52a46da2849a0d,0xb22905a2c26db49,0x4285698b5105e4e3,0x1612c25486c8a166,0x142dcec850a0ac06,0x6f5977fafebc6572,0x6cdb7d67f7afebd9,63580253584]) (by decide +kernel)
def d9_69 := st 3 [0x1a5f834204f96c7f,112]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_69 : LevelN true tar 9 d9_69 := g9 (hh 252 748 [0x94cda0784d41473,0x4f91a456b6d028e6,0x12d4d69bb7e97e88,0x33b248a126a921b2,0x256aeed90915b4a5,0x2a49292912ddddbf,0x1649b6d24692a492,0x32d110c882c91250,0x562c8a5248c8c587,0x62a92a4b4512cc62,0x1b8dc6e44a4b1612,0x754d314b82a25c2e,0xb74b84896e6b442,0x5cbebfbbff8516da,0x5492bf3afebc2cac,640124707066549]) (by decide +kernel)
def d9_70 := st 3 [0x2f07034bb070349f,69737]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_70 : LevelN true tar 9 d9_70 := g9 (hh 225 750 [0x29261680a49cb7b4,0x5c0705a3a5a5a5c0,0x69a924bb8572ee04,0x1d3844524971a800,0x65cbbbb0474e5802,0x3d7f5e977a8c08e9,0x36d6dedddd9fff7f,0x755b5b50b2bb21b3,0x174bef577def0b3d,0x25533f13bc43227,0x50050f7ab5b3f7bd,0x1a7e245d735492dd,0x36924db7771644b9,0x414fd6b644824a92,0x293f44937762f29d,5449]) (by decide +kernel)
def d9_71 := st 3 [0x7f07174bf07170bf,744]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_71 : LevelN true tar 9 d9_71 := g9 (hh 236 761 [0x6fa6dc6e371b8dff,0x70f3f0e17fd85b8d,0x71b8dc6ab7447fe7,0x19afc5f33bb4f5c6,0x6bfefa64dfddf689,0x2612ecd3081a6ab4,0x5dfbbfefa64dfddf,0x5ac2eedd769ad35f,0x3d0c1f3aed35da64,0x4c993264f4e1b9f2,0x393d04ae6e0794dc,0x193264d69e82db3b,0x3875dd87067769e9,0x69b802ed4e27267,0x386994e5261baec5,0x64ce6d87126bbbb2,0x1b9326bb4ce1234d,0x64ce4c9933aec50f,0x4c9aeeec3ed37264,0x6e4ce4ceb70af276,0x769935826b17e4ee,1299618542]) (by decide +kernel)
def d9_72 := st 3 [0x3c5e9747d07174bd,113]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_72 : LevelN true tar 9 d9_72 := g9 (hh 237 769 [0x5f4f536e371b8dc6,0x6980040d317d4fdf,0x1aeffbf97b2f7f77,0x7e5ecbdfddddfe2d,0x6ffb0bbbbf62ee9d,0x6f7efdfbfeffbf7f,0x27abbf97bdfbe982,0x1a7a0964d3d027a0,0x7935a7a0b74ec2af,0x1c29dda7a4d97b2,0x135805a60148cdb6,0x69aec3ed34d97b2f,0x6cbc9ac5cf315ece,0x58c0e7762ec9a6cb,0x34d777797935865e,0x3e164c374dc6cbd7,0x3d69aeffbe9937f7,0x73f7efbe9b71b8d9,0x677d326feeeef8be,0x7effb1d5dddfb177,0x16f7efdfbfeffbf7,1614202003424]) (by decide +kernel)
def d9_73 := st 3 [0x3b07040bf0703c9f,57473]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_73 : LevelN true tar 9 d9_73 := g9 (hh 206 778 [0x2defff7dab93c0b7,0x724916f3cf3c1dd8,0x6e5dfb9fddf93fb9,0x23b7bfeffb6afc9f,0x6f812625b03170e4,0x1ee3719ab2e5f5fd,0x726897a6a0c222ee,0x7d78eadb46073b17,0x5b7e9b46d7ec92eb,0x1b36d8d9224bad5d,0x6f5fd7f518765764,0x35b5b7b76f67ffdf,0x177def0b3dedadb]) (by decide +kernel)
def d9_74 := st 3 [0x1e5f97c7f07044af,768]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_74 : LevelN true tar 9 d9_74 := g9 (hh 254 780 [0x43fe036e371b8dc6,0x3082263f7efef05b,0x5f04dfddf4c25f9a,0x77c6133b1804eeff,0x3e01fddddfe2d577,0x4d7ecaeeefd8bca7,0x7e45dfbf7fca8bbe,0x7ef87f7f870bbf7e,0x1a6df1b7df377d5e,0x76df26fb4daa6d14,0x5b568bb6db54da36,0x2f66b7f8dc6ea35d,0x2609a2099bfbd7f0,0x7ef5f7d15f4df164,0x36db4623305cced5,0x7dffbfeff0b376db,0x1e79ff9e3dbcf3ce,2145803215]) (by decide +kernel)
def d9_75 := st 3 [0x443f9847f3083cbf,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_75 : LevelN true tar 9 d9_75 := g9 (hh 257 788 [0x4b9724b9e5cea1b4,0x27f73c927fe79616,0x692ee492ff927f7e,0x1d672ced071f41c7,0xa5dc9700eb30b40,0xa226e0976d4e22a,0x5ddc270e2a2a0e5c,0x4705a3a5b5246a14,0x2585a5c1614e4bbb,0x4b977774f4b0a7a0,0xb84dfc6e3751a9e,0x27f7afbef91b7efa,0x36a2899ada89866b,0x7b4b7cecda2889aa,0x56ed7f7afbe4c86f,0x4dadb6b6da00ba9d,94243853769578]) (by decide +kernel)
def d9_76 := st 3 [0x3b0803c9f0803cbf,65657]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_76 : LevelN true tar 9 d9_76 := g9 (hh 200 792 [0x35b8f5a22c5db32b,0x115dfd2ddada8c56,0x5dffdd212e818b87,0x54b85c6e349cbebf,0x33afebe5c244c535,0xcc1a68a5c2b5fb2,0x49215cb28449682f,0x5ddba4200354e042,0x354e5a5a17d4b22b,0x2d2e34368e969680,0x4aec14539600a298,0x3fd7f5f6a16e2f39,0x321b36d8d9224bb7,0x6b7567f7afebfa8d,1894]) (by decide +kernel)
def d9_77 := st 3 [0x3e31840bf0883caf,405633]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_77 : LevelN true tar 9 d9_77 := g9 (hh 267 797 [0x3bbeabbfbdef8fdf,0xc5e777ef95d8c5a,0x77c3df57bf22efdf,0xff80db8dc6e371a,0x79f84c73a78fdffe,0x5dddfbfef853dfdd,0x58c72777eef9f83f,0x6913fff7ffbf4f5f,0x61213e8f147a3c45,0x42c7964e5f5f917f,0x3f44a4888f2223c8,0x6a3d6d22141227e9,0x45e78ddbf4bf56b6,0x24818a6935e8f0d,0x6924924924615322,0x888f22140891a4f,0x29a44fd2fd129220,0x3f44a51644c93441,0x14948635322227e9,11684425]) (by decide +kernel)
def d9_78 := st 3 [0x205f990205f18c7e,808]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_78 : LevelN true tar 9 d9_78 := g9 (hh 174 807 [0x63218c63218c8ec3,0x62659818a620b990,0x32145cc0c5320314,0x442b09818a64318c,0x6318c85d13161cc,0x3201910c62630a99,0x491c78888630b10c,0x124924ad8220497c,0x47963c44be49fa49,0x326913f4bf44a416,0x2fd1294591334d10,0x2525218dcc8889fa,0x464931914cac9292,0x1525528ca260769a,0x25442c796c8c2e69,0x165c7644cf39b36b,0]) (by decide +kernel)
def d9_79 := st 3 [0x22102bccc3f9947f,0]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_79 : LevelN true tar 9 d9_79 := g9 (hh 312 809 [0x30e72b86e7c8d7ce,0x3f4bf44a4e03b4e4,0x4f0e22503b4c32f3,0x368a2a6836a9b70e,0x74b89b6d246a9523,0x228c9a3a54479370,0x2b894895251d23a5,0x591d282ae185cdfa,80836620156215091,0x15ad8566608f9a8c,0x36edfa5fa227c8d2,0x1aa486c89a26883a,0x568b126d9d924515,0x6edfa5fa2269b6ec,0x4924a449292912dd,0x4d936c9e224692a4,0x889193cc6444164,0x5d8caa692a494c6f,0x112092a49b4926db,0x68abadd00f59aee8,0x200a1ba2d6c2b53d,0x5c59134cd107cdbb,0x1b18e4eeec9050b5,0x1052492593c44fd1]) (by decide +kernel)
def d9_80 := st 3 [0x2f34044af0899cae,70473]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_80 : LevelN true tar 9 d9_80 := g9 (hh 273 818 [0x498de4c6f2614ade,0x7ba84c2637b7b7b7,0x5d350842698de4c6,0x20985946f4ade509,0x5e8deb7942b29a85,0x30c98bd260a506f1,0x4de8de8659318f4c,0x75bc6f46f5bc0639,0x2fe3e3ea3502800d,0x7f7a818f8f8d50ff,0x3d5548d1aa5b2a54,0x7d018d1a030ea9fd,0x340c731818e68c6b,0x36d20b23520a82ba,0x463fc28631f18f93,0x78f7c063e031f001,0xcbdfbe5f787ef8f,0x63e9818fa863e98,0x1f1f4c71f4c71f4c,0x71f4c750f8fa6130,0x284df35084663e98,0x5f8a867d4affa857,0x5661d40affa8ea3a,0x7fa8e31f196cff17,1048335]) (by decide +kernel)
def d9_81 := st 3 [0x2f089a8af089a4ae,70489]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_81 : LevelN true tar 9 d9_81 := g9 (hh 270 834 [0x3ea060301800c143,0x530180d30984c260,0x6a15d4284e135084,0xa159cd42a298595,0x50283a8ea3a8ea,0x698c7e630d98bda6,0x40a000b750318c65,0xdc6eaa1f52377ba,0x4fa94bfaaeaafd7f,0x2a6d5226b9f52213,0x2a95136da4a94da3,0x2aa952a5282526a9,0x24d570bfa1d53faf,0x43406a5282c82a09,0x2520a52a5298de52,0x44db692a53c70a41,0x5013699a85294d42,0x252a959973057266,0x2442d3526a033f35,0x2e65552952a0b2a5,0x104c61d3414a9566,95724605395005603]) (by decide +kernel)
def d9_82 := st 3 [0x2f36844af089b0af,70513]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_82 : LevelN true tar 9 d9_82 := g9 (hh 298 855 [0x630fef71fdefd5c6,0x1a4cffe33298db8d,0x7cae00a5084e616e,0x15fdbd2ba84e3351,0x1efa94a57e2a49f5,0x3dfbe5e1783df1fe,0x2bdbd1fadeadeb9,0x2f9fe7e1accfa94a,0x7fedeb82b276f5c6,0x504de79e94aafff0,0x52a56e977415d9e7,0x379434a9a867f352,0x341341435291a985,0x54aa550d952a73d0,0x29ab74bba5552a54,0x73550bca5294a86b,0x577e5410a32198c3,0x1654a4150584defc,0x143406a52926db48,0x5294a54a95298de5,0x5492a53ca39429b7,0x3899f94aa0253685,0x256e97747e035cc2,0x2a40d730d0cd5295,0x52952b74a7e8b2a,0x66abbf29f8621354,356601944]) (by decide +kernel)
def d9_83 := st 3 [0x2f0884ca7089bcaf,70529]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_83 : LevelN true tar 9 d9_83 := g9 (hh 284 867 [0x509ae7f7b8f8fef7,0x6fa94a000057e140,0x17b7a1accfdf1fe3,0x36e371bab8c5efdf,0x3409fe3379f199cc,0xbcfffc69931a5cc,0x1ff0bcaea1394d42,0xa967c6ab35286a1,0x617a17a17a17babf,0x6a1b0cd4a50d667f,0x5d42f71984ff17c4,0x2b2b2fff0ffc2f78,0xbe2cac656565656,0x781ef3c4622bf489,0x2fc15e9d7e09d4eb,0x6833afc33a98cd27,0x4408626576434d98,0x69e206a33c409ce7,0x76635b995d96206a,0x22bb21b44c6c531a,0x7afe371ba8c41760,0x4fa8cd67c9dee3e4,0x22749a2199bfa34e,0x349a905924152436,0x7debc9020227af45,0x226d26415a4f1894,0x46d33225249fa246,667553436534]) (by decide +kernel)
def d9_84 := st 3 [0x2f089c8af38844af,70553]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_84 : LevelN true tar 9 d9_84 := g9 (hh 292 878 [0x557557ebf8dc6eaa,0x5058fdb6a62f7bbf,0x75fd7a9b6d54d952,0x6adaab42edb42dfd,0x5b64db6da9d7abb6,0x706d536ef37c6dfb,0x176dbc5db6837c1b,0x2fe371ba8d7695b2,0x1bfa34f9f519b4ff,0xa9a6b644eb34435,0x466337df7afebdb5,0x36a9ddadb682b676,0x62e480cb936a6db4,0x3921c9524a92531b,0xdd5444ddb3d0448,0x52a7f55d55fafe37,0x292a25fdebfaf8b2,380031561]) (by decide +kernel)
def d9_85 := st 3 [0x761fcea3f9d07f]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_85 : LevelN true tar 9 d9_85 := g9 (hh 305 887 [0x3b9b9cae227c8d22,0xf2c3d6b6e05f4c2,0x1b5a488122bb5bb6,0x4db692349524da49,0x649258797221c9b8,0x2ddb0f2bad6db6ca,0x23e8384168764949,0x21497082d0a5c921,0x38416852e490a045,0x4542976508ae5dc9,0x3284508ae5d941c2,0x6eca59142b976169,0x44f8888644452e5d,0x3b22220b58111288,0x15ddd910c8894445,0x4c1f13dd6e812132,0x57e6090984f26090,0x73dd6e80e73b22b0,0x34f7421d995d901c,0x5badd6eac8af7427,0x739d9111595d96e,0x4aeeec80e73dd6e8,0x15d9595d95915915]) (by decide +kernel)
def d9_86 := st 3 [0x703f9dc7f0904cb7,1]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_86 : LevelN true tar 9 d9_86 := g9 (hh 264 890 [0xeedbb0b3de167bd,0x7d7bfbd7f1b8dd46,0x7bd7c5913bcd10f4,0xdbf7692d8d9b5b7,0x57f5fc6eeeaebef9,0x6db5a6f837cad7f7,0x56db6da36d536db6,0x7d7dab6366db55cb,0x71b8c766d6d5fdeb,0x5edc7efdf7df8dc6,0x5a5d09e269742209,0x3fbbfc5aaefdf0b0,0x5dfb2bbfefa5d25d,0x777c1433050cffbb,0x2bdf1fbf7efdfbbf,0x6fdff7fdfbf7efdf,94079]) (by decide +kernel)
def d9_87 := st 1 [124031]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p9_87 : LevelN true tar 9 d9_87 := g9 (hh 91 893 [0x36f3cbefb8fdff3c,0x64fee7924be1152e,0x77efdfbf7cae4fef,0x4bbf7efdfbe3f7d5,0x7bfeffbbfee793fb,118]) (by decide +kernel)
set_option maxRecDepth 18000 in
def d9 := (((((((d9_0 ++ d9_1) ++ (d9_2 ++ d9_3)) ++ ((d9_4 ++ d9_5) ++ (d9_6 ++ d9_7))) ++ (((d9_8 ++ d9_9) ++ (d9_10 ++ d9_11)) ++ ((d9_12 ++ d9_13) ++ (d9_14 ++ d9_15)))) ++ ((((d9_16 ++ d9_17) ++ (d9_18 ++ d9_19)) ++ ((d9_20 ++ d9_21) ++ (d9_22 ++ d9_23))) ++ (((d9_24 ++ d9_25) ++ (d9_26 ++ d9_27)) ++ ((d9_28 ++ d9_29) ++ (d9_30 ++ d9_31))))) ++ (((((d9_32 ++ d9_33) ++ (d9_34 ++ d9_35)) ++ ((d9_36 ++ d9_37) ++ (d9_38 ++ d9_39))) ++ (((d9_40 ++ d9_41) ++ (d9_42 ++ d9_43)) ++ ((d9_44 ++ d9_45) ++ (d9_46 ++ d9_47)))) ++ ((((d9_48 ++ d9_49) ++ (d9_50 ++ d9_51)) ++ ((d9_52 ++ d9_53) ++ (d9_54 ++ d9_55))) ++ (((d9_56 ++ d9_57) ++ (d9_58 ++ d9_59)) ++ ((d9_60 ++ d9_61) ++ (d9_62 ++ d9_63)))))) ++ (((((d9_64 ++ d9_65) ++ (d9_66 ++ d9_67)) ++ ((d9_68 ++ d9_69) ++ (d9_70 ++ d9_71))) ++ (((d9_72 ++ d9_73) ++ (d9_74 ++ d9_75)) ++ ((d9_76 ++ d9_77) ++ (d9_78 ++ d9_79)))) ++ (((d9_80 ++ d9_81) ++ (d9_82 ++ d9_83)) ++ ((d9_84 ++ d9_85) ++ (d9_86 ++ d9_87)))))
set_option maxRecDepth 18000 in
theorem p9 : LevelN true tar 9 d9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p9_0 p9_1) (LevelN_append p9_2 p9_3)) (LevelN_append (LevelN_append p9_4 p9_5) (LevelN_append p9_6 p9_7))) (LevelN_append (LevelN_append (LevelN_append p9_8 p9_9) (LevelN_append p9_10 p9_11)) (LevelN_append (LevelN_append p9_12 p9_13) (LevelN_append p9_14 p9_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p9_16 p9_17) (LevelN_append p9_18 p9_19)) (LevelN_append (LevelN_append p9_20 p9_21) (LevelN_append p9_22 p9_23))) (LevelN_append (LevelN_append (LevelN_append p9_24 p9_25) (LevelN_append p9_26 p9_27)) (LevelN_append (LevelN_append p9_28 p9_29) (LevelN_append p9_30 p9_31))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p9_32 p9_33) (LevelN_append p9_34 p9_35)) (LevelN_append (LevelN_append p9_36 p9_37) (LevelN_append p9_38 p9_39))) (LevelN_append (LevelN_append (LevelN_append p9_40 p9_41) (LevelN_append p9_42 p9_43)) (LevelN_append (LevelN_append p9_44 p9_45) (LevelN_append p9_46 p9_47)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append p9_48 p9_49) (LevelN_append p9_50 p9_51)) (LevelN_append (LevelN_append p9_52 p9_53) (LevelN_append p9_54 p9_55))) (LevelN_append (LevelN_append (LevelN_append p9_56 p9_57) (LevelN_append p9_58 p9_59)) (LevelN_append (LevelN_append p9_60 p9_61) (LevelN_append p9_62 p9_63)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append p9_64 p9_65) (LevelN_append p9_66 p9_67)) (LevelN_append (LevelN_append p9_68 p9_69) (LevelN_append p9_70 p9_71))) (LevelN_append (LevelN_append (LevelN_append p9_72 p9_73) (LevelN_append p9_74 p9_75)) (LevelN_append (LevelN_append p9_76 p9_77) (LevelN_append p9_78 p9_79)))) (LevelN_append (LevelN_append (LevelN_append p9_80 p9_81) (LevelN_append p9_82 p9_83)) (LevelN_append (LevelN_append p9_84 p9_85) (LevelN_append p9_86 p9_87)))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
def g10 {st : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := st) (nl := 262) (nx := toC16 d9) hs cfg p9 (by decide +kernel) rfl
def d10_0 := st 2 [603455615]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_0 : LevelN true tar 10 d10_0 := g10 (hh 143 219 [0xc063180c63e02c3,0x18c1ac390318c063,0x1d786318f81b0c06,0x40c6319db81d7a2c,0x318c9400128e38e3,0x12818c603180000c,0x5e1b0ebc16181280,0x58603e7839e0eb0e,0x318c7cf073c27b80,89010899299395456,0x103000018c6313c0,0x460318c1ac3018c7,0x9e013c318c0631,101475]) (by decide +kernel)
def d10_1 := st 2 [1677199487]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_1 : LevelN true tar 10 d10_1 := g10 (hh 137 251 [0xebc3180c63e06c3,0x18c1ac390318c063,0x43af3d875e5b0c06,0x49d06a8274d06a86,0x5035aa035400c631,0xc60d034318c64e9,0x4d8604e809d0c630,0x60064980ebd561c8,0x5860391224480324,0x1300324c06318f80,0x2c301c891224019,0x631c8180000c6318,0x5872244890318e40,232331698948]) (by decide +kernel)
def d10_2 := st 2 [2750943359]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_2 : LevelN true tar 10 d10_2 := g10 (hh 186 278 [0x76318c75e0b0ebc3,0x58775e3b0eebc318,0x47611eae3d047a01,0x1d8ec071eaec0631,0xbb018c63b00be06,0x18ec076031d8ec06,0x3bb1858ec77202d6,0xc75eb18c763b18c,0x632018cb818c863,0x4a410c8086403190,0x761d7864318c8631,0x782c3218c63218c8,0x3201e821e801e80a,0x464004403d04318c,0x4431900c88008631,274821]) (by decide +kernel)
def d10_3 := st 2 [3824687231]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_3 : LevelN true tar 10 d10_3 := g10 (hh 181 304 [0x1c0daaf52818579a,0x30d528074cdae38e,0x471c71d8a501099f,0xe05fa94045a74a3,0x5806802435c71c70,0x68001a185b81f123,0x1b71575c71c70000,0x681ae38e3803b700,0xe01a06b8e38e3b0,0x71c07603b1c71c07,0x49786030af25ee38,0x2331c71c71575c57,0x30b703e246600002,0x7b8e38e000000000,0x7300ff9a5e0754d2,0x5c71c71984bc10a9,0x380944d2f045e697,0x638cc006632dc55d,0x71c701c700001c71,0x38e38e0330198]) (by decide +kernel)
def d10_4 := st 2 [4898431103]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_4 : LevelN true tar 10 d10_4 := g10 (hh 188 346 [0x715ecc301e6af328,0x244c03304d261c48,0x30b703e38e380cc1,0x70ca380cc0019800,0x4d9403b26ca38e38,0x471c719a448cc100,0x94cd9404626ca3,0x22dc480b7013b9f,0x1c71c719a448cdc,0x523371c71238e000,0x68615e2e38e38919,0x6e75c71c7032af39,0x64c8203373a076c,0x44305c71c704e741,0x4c801ae8b80e09ce,0x2c132029040014a,0x3821f1c171c0ca41,0x705c71c7013c9f1c,0x5c105ae676e0b8,0x20e08800b8e38e08,794034986096]) (by decide +kernel)
def d10_5 := st 2 [5972174975]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_5 : LevelN true tar 10 d10_5 := g10 (hh 192 374 [0x4f8af79d0ec615eb,0x6316001389df016b,0x645858e761722c00,0x21b7163e38be381d,0x761029f9d03ba7e7,0x3ae38e38bf3a086c,0x45f1c71c04aa777e,0x6b985b8b0b2cf8e3,0x38e2c02f8e38e2c2,0x77c7161c585d871c,0x130808da38bbe2ee,0x575b403be7b4038,0x5a0615eda2448912,0x6808da394040c2bd,89395015099633862,0x9122448080a8cc2,0x470101489870100,0x3e4c202e33080808,0x169012244890101,2387724802,0x7281842da478c489,6673476962088,8057374015488000]) (by decide +kernel)
def d10_6 := st 2 [7045918847]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_6 : LevelN true tar 10 d10_6 := g10 (hh 201 405 [0x5aaf0bd0da18579a,0xd0070d712fc1349,0x6efc36a478c48912,57445151906543,0x5fa5f85e800001a0,0x342f40f09b40e19c,0x5dfbbf77e9122448,0x4b262f4c302f5df,0x11224486ac625f9a,0x5ca7dfbbf77eefd,0x24486a5f82fb397e,0x3f35df9a9122478c,0x7bbf2da4003400d7,0x4050140a8efddfbb,0x50cabc2a0615e281,0x15011099342a32e9,0xe182fa1512f5f44,0x38200e0286ba2215,0x1a6141341539850d,0x4282fa0a028fa20b,0xa411bf034417e9,0x52f5f43290419899,0x79902f010fea5e8,0x2000fa6a5e9a2683,0x4bd106ae641a99b,0x5f5f416297afa2]) (by decide +kernel)
def d10_7 := st 2 [8119662719]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_7 : LevelN true tar 10 d10_7 := g10 (hh 216 432 [0x14d6c038e69932d8,0x3602233b41e5b00f,0x776b6132d85509ad,0x42bd63baf2d8096c,0x1a6b4c1549a6d181,0xb9cd3264c9ac2cf,0x18c62f8b00004d76,0x4c31330c44ef80e1,0x550aa135868e61a2,0x435d30d6cc35934c,0x6e260bc1b798005,0x3b9516aa13582a8b,0x39161909dc8bb951,0x6d5458d32a8bb4c1,0x30db4cdfad542a81,0x713baf2e81d8c2bd,0x1a99b401c5f14f04,0x458676761722e5e8,0x69e37eb37e37e1dc,0x7a9e5d0aa036d3b1,0x6da5d00f39b503d4,0x3a0dfa9eb5d01129,0x1d3cd48c5dae8a79,0x1eb0b44e9eb682ab,0x75d85d274f53d4f5,0x4936831730c54ee9,0x299b54f346fcd586,0x3037eb0000db4ec3,0x7d774f5ddd9bf53d,13]) (by decide +kernel)
def d10_8 := st 2 [9185017983]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_8 : LevelN true tar 10 d10_8 := g10 (hh 169 451 [0x55e08f0c806015e2,0x40382e07414a9957,0x52095406e261b79,0x5efa194820ca4c8,0x17a0d5cc87f40bc4,0x49c781cb38f0ea3d,0x7044e641059c781e,0xf4cbea3c0bdf451,0x74e303a09fcca3c1,0x1d0ebe882d331d10,0x3193220bfcc745f4,0x740bc0bdf441a598,0x30dc4c36f30d5ccb,0x2f1070661c0986fe,0x4f1149e205efa200,0x4d3e384c17d7d114,0x2460f2601f134c03,0x2600130009891224,0x701409a8c2602433,0xe03891c48e02af3,0x24701809f01759f0,0x4cc35f3000091224,0x71c701ca9870a61b,2888]) (by decide +kernel)
def d10_9 := st 2 [10267150463]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p10_9 : LevelN true tar 10 d10_9 := g10 (hh 209 474 [0x55e81cf387a1e57a,0x2245841e6af40f99,0x2eca1e57a9e887ae,0x14198cabd63baf11,0x2e448b8782b13878,78207453840555279,0x39122f820b1cef8b,0x457650f4f44f443d,0x2c0833b3b0c84ec0,0x39172245c8917224,0x58c8aec83bb39161,0x71489173d043b9e8,0x2c2c132af58c8775,0x264161989905f05c,0x2c65203bb3b0b0ca,0x2ea448b1debd16bd,0x7a985d03a2788c40,0x2fab9122f0602e81,0x50a65765f5af5af,0x6ae448bc40566788,0x489165765f588c47,0x32bb2fad7ad7afab,0x489161d59ebd4891,0x4a448b0eecee45c8,349]) (by decide +kernel)
def d10 := ((((d10_0 ++ d10_1) ++ (d10_2 ++ d10_3)) ++ ((d10_4 ++ d10_5) ++ (d10_6 ++ d10_7))) ++ (d10_8 ++ d10_9))
theorem p10 : LevelN true tar 10 d10 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append p10_0 p10_1) (LevelN_append p10_2 p10_3)) (LevelN_append (LevelN_append p10_4 p10_5) (LevelN_append p10_6 p10_7))) (LevelN_append p10_8 p10_9))
def d11_0 := st 1 [63]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem p11_0 : LevelN true tar 11 d11_0 := levelStep_fast (nl := 20) (nx := toC16 d10) (hh 59 219 [0x2405782bc1c715e,0x415ee2bddb1c48af,0x5b80e24701c0057,0xed8e240048e0380,0x901db1c000071db,0x1c76c701202476c7,950]) cfg p10 (by decide +kernel) rfl (by decide +kernel)
def d11 := d11_0
theorem p11 : LevelN true tar 11 d11 := p11_0
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem low : LowN true roots tar 12 := lowSearch base p11 (by decide +kernel)
end C34
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf 0x7f003c7a7a7a30) t) : 14 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := 0x7f003c7a7a7a30) (Tp := C34.tar) (V := 14) (p0 := 34) (p1 := 38) (p2 := 54) (p3 := 55) (by decide +kernel) (by decide +kernel) C34.base C34.low h hlt
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness127802 : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem legal127802 : FanInTwo witness127802 := by simp [FanInTwo, witness127802]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem upper127802 : HasCircuitSize 6 (fOf 0x7f003c7a7a7a30) 14 :=
  ⟨witness127802, legal127802, by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127802__k14_aux

theorem PEqualNP.Outside.V_meta_127802__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35747581795138096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (35747581795138096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_127802__k14_aux.upper127802, PEqualNP.Outside.V_meta_127802__k14_aux.exactLower⟩
