import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127498__k13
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
def w6 : Nat := 17216961135462248174
def w7 : Nat := 17506321826814554866
def w8 : Nat := 9982943851654580874
def w9 : Nat := 723401728380766730
def w10 : Nat := 9291067801709084912
def w11 : Nat := 18374966859414961920
def w12 : Nat := 47851476196393130
def w13 : Nat := 13898320521606512864
def w14 : Nat := 9799982325021313024
def w15 : Nat := 18413248040372076424
def w16 : Nat := 38281180957114504
def w17 : Nat := 8574984534393648896
def w18 : Nat := 12249977906276641280
def w19 : Nat := 2497847057451721386
def w20 : Nat := 14766965554206919918
def w21 : Nat := 14719114078010526788
def w22 : Nat := 12259548201515919906
def w23 : Nat := 15914838024376868060
def w24 : Nat := 18085043209519168250
def w25 : Nat := 3472328296227680304
def w26 : Nat := 18229723555195321596
def w27 : Nat := 868082074056920076
def w28 : Nat := 11574427654092267680
def w29 : Nat := 13889313184910721216
def w30 : Nat := 5787213827046133840
def w31 : Nat := 17721934948970067440
def w32 : Nat := 18422818335611355050
def w33 : Nat := 6124988953138320640
def w34 : Nat := 8594125124872206148
def w35 : Nat := 18442505391958978800
def w36 : Nat := 18446612720724707464
def w37 : Nat := 8596385755139178316
def w38 : Nat := 18446462603027742720
def w39 : Nat := 3674993371882992384
def w40 : Nat := 18446683364346808520
def w41 : Nat := 3963228146148325120
def w42 : Nat := 12295003594639319200
def w43 : Nat := 18070969245931993800
def w44 : Nat := 18431257216205519560
def w45 : Nat := 3678384317283450636
def w46 : Nat := 18446674533894045888
def w47 : Nat := 3674997769929504512
def w48 : Nat := 18374686483949813760
def w49 : Nat := 48038393173158570
def w50 : Nat := 18432388630850633676
def w51 : Nat := 12295014589755599520
def w52 : Nat := 18446727516610621680
def w53 : Nat := 14754004313567183040
def w54 : Nat := 9836002875711455360
def w55 : Nat := 8606502516247523440
def w56 : Nat := 8574984826451425092
def w57 : Nat := 12249978490392193672
def w58 : Nat := 14468034567615334600
def w59 : Nat := 18431262713763659720
def w60 : Nat := 9847833801217706154
def w61 : Nat := 18084822448200102450
def w62 : Nat := 14482108531202509050
def w63 : Nat := 14699974363705298124
def w64 : Nat := 14411739572260096200
def w65 : Nat := 18014674250576755400
def w66 : Nat := 3602934678316659200
def w67 : Nat := 12295005793662575264
def w68 : Nat := 18374742559042843392
def w69 : Nat := 5790039614879849050
def w70 : Nat := 8598902554435612752
def w71 : Nat := 14757382013288497344
def w72 : Nat := 18082228416801733360
def w73 : Nat := 6293684445246892200
def w74 : Nat := 8596376959046154060
def w75 : Nat := 17350393305384942280
def w76 : Nat := 18445331179792694010
def w77 : Nat := 14756264943834155208
def w78 : Nat := 14755134628700669124
def w79 : Nat := 9839393821111913612
def w80 : Nat := 2461826506761579050
def w81 : Nat := 12297679264776069666
def w82 : Nat := 18374967735588290508
def w83 : Nat := 12295089682963820268
def w84 : Nat := 4921392383256185932
def w85 : Nat := 14770338907421329658
def w86 : Nat := 14479293781434747130
def w87 : Nat := 6150327585153374810
def w88 : Nat := 18446742978492890880
def w89 : Nat := 11574438692158220970
def w90 : Nat := 18442521884633399280
def w91 : Nat := 18442390561713326208
def w92 : Nat := 17361526685252487304
def w93 : Nat := 71926236774893704
def w94 : Nat := 17361657973812822000
def w95 : Nat := 18442371801296172912
def w96 : Nat := 150117696964744
def w97 : Nat := 12250053549240676044
def w98 : Nat := 48076068626287854
def w99 : Nat := 71776119077928960
def w100 : Nat := 8608472841084956784
def w101 : Nat := 18432372086636605632
def w102 : Nat := 12249978636421081770
def w103 : Nat := 57421771435671756
def w104 : Nat := 18442296759627559728
def w105 : Nat := 225176545447116
def w106 : Nat := 8606510212828919664
def w107 : Nat := 4921383587163161676
def w108 : Nat := 9871759028214794376
def w109 : Nat := 8102107054445983600
def w110 : Nat := 11574438649208548000
def w111 : Nat := 15987163847729205456
def w112 : Nat := 2459565876494606882
def w113 : Nat := 17361654726817545468
def w114 : Nat := 13524503954103251120
def w115 : Nat := 18374910784321932288
def w116 : Nat := 14700029562624999168
def w117 : Nat := 18431202240624117960
def w118 : Nat := 14483515691338025160
def w119 : Nat := 18374906386275420160
def w120 : Nat := 14411799186406178560
def w121 : Nat := 280375465148160
def w122 : Nat := 3978648796731473920
def w123 : Nat := 3978709269871015680
def w124 : Nat := 14468095040754876360
def w125 : Nat := 14699973487531969536
def w126 : Nat := 18084988019189401800
def w127 : Nat := 70644695842880250
def w128 : Nat := 579284341248100362
def w129 : Nat := 275951648832250
def w130 : Nat := 14411738713266636800
def w131 : Nat := 18014674465325120250
def w132 : Nat := 70589720261478650
def w133 : Nat := 18442508690493862896
def w134 : Nat := 18014678665803136716
def w135 : Nat := 70594135487859966
def w136 : Nat := 14482108316454144200
def w137 : Nat := 12297818344407081120
def w138 : Nat := 17361652519204354810
def w139 : Nat := 14757386428514878660
def w140 : Nat := 18432377601374614980
def w141 : Nat := 3675002210925689610
def w142 : Nat := 11038065953290
def w143 : Nat := 18446687779573189836
def w144 : Nat := 2825787833715210
def w145 : Nat := 17940925822386501882
def w146 : Nat := 720586978613004810
def w147 : Nat := 17365863605790044400
def w148 : Nat := 723392897928004098
def w149 : Nat := 2823588810459146
def w150 : Nat := 14771750482783227084
def w151 : Nat := 14465782733441386688
def w152 : Nat := 18082007689842405936
def w153 : Nat := 14757245141270676548
def w154 : Nat := 18446649520004508160
def w155 : Nat := 12249982355862760972
def w156 : Nat := 6196760605450260720
def w157 : Nat := 5832254960111211772
def w158 : Nat := 11574436484545030312
def w159 : Nat := 17207386390636849856
def w160 : Nat := 17364456273855836410
def w161 : Nat := 47864687515798702
def w162 : Nat := 18398876083363901520
def w163 : Nat := 14771737443262513392
def w164 : Nat := 17316618008978848852
def w165 : Nat := 14766952342887514346
def w166 : Nat := 150263725852842
def w167 : Nat := 18446650250148948650
def w168 : Nat := 18374967443530514312
def w169 : Nat := 18374817325833549568
def w170 : Nat := 14757282670694917734
def w171 : Nat := 12297791853048793224
def w172 : Nat := 3688654460263906224
def w173 : Nat := 18429010913949450184
def w174 : Nat := 4539688898585966336
def w175 : Nat := 17348141505570732744
def w176 : Nat := 13902833028997105914
def w177 : Nat := 18374780672582636970
def w178 : Nat := 187647121205930
def w179 : Nat := 18374967589559402410
def w180 : Nat := 12153149036796881064
def w181 : Nat := 18446648042535757992
def w182 : Nat := 6293499005738876928
def w183 : Nat := 12150897202622933152
def w184 : Nat := 18446612866753595562
def w185 : Nat := 18442334280461866320
def w186 : Nat := 18446650207199275680
def w187 : Nat := 12152963597288865792
def w188 : Nat := 185439508015272
def w189 : Nat := 17868014964358770928
def w190 : Nat := 18446641419696186018
def w191 : Nat := 18420464246856000162
def w192 : Nat := 11719107999768421026
def w193 : Nat := 11745285172608606882
def w194 : Nat := 15948882701131829328
def w195 : Nat := 11574436450185291936
def w196 : Nat := 12288248057757737088
def w197 : Nat := 6158479458852884592
def w198 : Nat := 12288259087233755784
def w199 : Nat := 9836011671804479616
def w200 : Nat := 18374950366740541440
def w201 : Nat := 2459574706947369514
def w202 : Nat := 9581324715297322
def w203 : Nat := 17364467268972116730
def w204 : Nat := 6147501797319659600
def w205 : Nat := 9799982909136865416
def w206 : Nat := 6187190318800916688
def w207 : Nat := 12297904441321516782
def w208 : Nat := 9847824962175008928
def w209 : Nat := 1080880455034605324
def w210 : Nat := 2450004420298025482
def w211 : Nat := 18082228459751406330
def w212 : Nat := 48001009777805482
def w213 : Nat := 18082219620708709104
def w214 : Nat := 12294864506418373152
def w215 : Nat := 17294087280553685184
def w216 : Nat := 17294100526232829132
def w217 : Nat := 11574511543393512684
def w218 : Nat := 17364465069948860666
def w219 : Nat := 2964876054661258
def w220 : Nat := 11577326301751209198
def w221 : Nat := 9838265713591618186
def w222 : Nat := 47862471312673450
def w223 : Nat := 12249977949226314250
def w224 : Nat := 14766965545616985324
def w225 : Nat := 14719114112370265164
def w226 : Nat := 3689358749001268284
def w227 : Nat := 71793642544500720
def w228 : Nat := 17361643688751592178
def w229 : Nat := 18446639212082995360
def w230 : Nat := 18429010879589711808
def w231 : Nat := 12295568752206062242
def w232 : Nat := 17940362863843014904
def w233 : Nat := 18446736347063384312
def w234 : Nat := 273744035641592
def w235 : Nat := 17870556004450629632
def w236 : Nat := 69806859392385272
def w237 : Nat := 18446471433480505352
def w238 : Nat := 578721382704613384
def w239 : Nat := 17938111029669066992
def w240 : Nat := 1080880403494997760
def w241 : Nat := 1083132237668945672
def w242 : Nat := 280959580700552
def w243 : Nat := 18446463187143295112
def w244 : Nat := 17866052336102733808
def w245 : Nat := 18446593444911478528
def w246 : Nat := 12297641735351828480
def w247 : Nat := 1085086035472220160
def w248 : Nat := 1085094865924982792
def w249 : Nat := 18374836017531226112
def w250 : Nat := 71776703193481352
def w251 : Nat := 17361650311591164152
def w252 : Nat := 8608349214746279936
def w253 : Nat := 18446463333172183210
def w254 : Nat := 281251638476748
def w255 : Nat := 18446463479201071308
def w256 : Nat := 8608424273594762308
def w257 : Nat := 71776995251257548
def w258 : Nat := 281406257299440
def w259 : Nat := 10342674360942759816
def w260 : Nat := 18446479095702163200
def w261 : Nat := 9838254675525664896
def w262 : Nat := 3689345503322124336
def w263 : Nat := 10344636989198796936
def w264 : Nat := 18413117198488340616
def w265 : Nat := 8608480056630015744
def w266 : Nat := 12297828652328593920
def w267 : Nat := 1085102528146640640
def w268 : Nat := 9838394347862163336
def w269 : Nat := 12297642465496268970
def w270 : Nat := 18446729724223812338
def w271 : Nat := 18446500132451983906
def w272 : Nat := 1085088243085410818
def w273 : Nat := 4919281870686178508
def w274 : Nat := 2459791053040053998
def w275 : Nat := 3399973773903864354
def w276 : Nat := 13889326430589865164
def w277 : Nat := 18393901841219077188
def w278 : Nat := 4971767573646361668
def w279 : Nat := 3689292520605548544
def w280 : Nat := 17577817561837401072
def w281 : Nat := 3617229403222899450
def w282 : Nat := 3675217672255110912
def w283 : Nat := 1085099281151364108
def w284 : Nat := 18014673391583296000
def w285 : Nat := 70369817935872250
def w286 : Nat := 14468089757945101050
def w287 : Nat := 57646071807790284
def w288 : Nat := 14757394382794312704
def w289 : Nat := 14757170958595522764
def w290 : Nat := 14757397466580831950
def w291 : Nat := 18374966902364634890
def w292 : Nat := 18374955864298681600
def w293 : Nat := 18446686903399861248
def w294 : Nat := 224300372118528
def w295 : Nat := 722838769837279752
def w296 : Nat := 1084258154755919628
def w297 : Nat := 18446518678120772352
def w298 : Nat := 144689176128915978
def w299 : Nat := 18229710309516177648
def w300 : Nat := 723399520767576072
def w301 : Nat := 578723590317804042
def w302 : Nat := 17578658688232845552
def w303 : Nat := 71777149870080240
def w304 : Nat := 4957412933946328268
def w305 : Nat := 18446738511726902000
def w306 : Nat := 275908699159280
def w307 : Nat := 17361652476254681840
def w308 : Nat := 6172840429334713770
def w309 : Nat := 18378344610675883788
def w310 : Nat := 18446475848706886668
def w311 : Nat := 13245679143948
def w312 : Nat := 18422593451123684130
def w313 : Nat := 18446727559560294650
def w314 : Nat := 18374779942438196480
def w315 : Nat := 17510262536618963712
def w316 : Nat := 6125139362893061580
def w317 : Nat := 17651011002943470844
def w318 : Nat := 18394108034009071564
def w319 : Nat := 13474826163322893056
def w320 : Nat := 14468025737162571968
def w321 : Nat := 18085032171453214960
def w322 : Nat := 3617006434290642992
def w323 : Nat := 6076759957906455804
def w324 : Nat := 14757320200119158920
def w325 : Nat := 18432294880304474760
def w326 : Nat := 14771675569963632810
def w327 : Nat := 14757432788391882478
def w328 : Nat := 868084281670110734
def w329 : Nat := 37529424241186
def w330 : Nat := 186916976765440
def w331 : Nat := 730144440490
def w332 : Nat := 18229714724742558964
def w333 : Nat := 13889322015363483848
def w334 : Nat := 3472330503840870962
def w335 : Nat := 17294097451036244480
def w336 : Nat := 67555068168110330
def w337 : Nat := 14757245725386228940
def w338 : Nat := 14699974071647521928
def w339 : Nat := 1080880446444670730
def w340 : Nat := 14757394674852088900
def w341 : Nat := 17361641524088074490
def w342 : Nat := 57571305017084108
def w343 : Nat := 18442510889517118960
def w344 : Nat := 18229538115687306324
def w345 : Nat := 18226345803934399728
def w346 : Nat := 187501092317832
def w347 : Nat := 18432201129758315844
def w348 : Nat := 17365019232399323388
def w349 : Nat := 3675143635608845226
def w350 : Nat := 187604171532960
def w351 : Nat := 14754017507706719424
def w352 : Nat := 13892690936171643084
def w353 : Nat := 12297643942965019138
def w354 : Nat := 11721359833942368938
def w355 : Nat := 12252229740450589192
def w356 : Nat := 12295577548299086498
def w357 : Nat := 624321024727058602
def w358 : Nat := 12297650565804591112
def w359 : Nat := 12297820552020271778
def w360 : Nat := 18374966910954569484
def w361 : Nat := 18374953665275425536
def w362 : Nat := 17508573660988502778
def w363 : Nat := 18446500716567536298
def w364 : Nat := 278107722415344
def w365 : Nat := 12297679848891622058
def w366 : Nat := 17361654675277937904
def w367 : Nat := 3732415143318664140
def w368 : Nat := 3746767223218188528
def w369 : Nat := 18084480250975681272
def w370 : Nat := 18446650104120060552
def w371 : Nat := 16544214028044
def w372 : Nat := 18082791375345220338
def w373 : Nat := 18446649666033396258
def w374 : Nat := 12297828798357482018
def w375 : Nat := 18389305796714557488
def w376 : Nat := 18446730815145505776
def w377 : Nat := 11577242446809702570
def w378 : Nat := 17506330657267317498
def w379 : Nat := 2459715994191571626
def w380 : Nat := 12153140206344118432
def w381 : Nat := 18085041001905977592
def w382 : Nat := 18085034379066405618
def w383 : Nat := 12249828372695228928
def w384 : Nat := 47850892080840738
def w385 : Nat := 17294099650059500544
def w386 : Nat := 67555076758044924
def w387 : Nat := 17294086455919964160
def w388 : Nat := 6124989245196096836
def w389 : Nat := 18422743568820648874
def w390 : Nat := 1081092385900908492
def w391 : Nat := 17940365071456205562
def w392 : Nat := 9838301035402668714
def w393 : Nat := 12297829339523361440
def w394 : Nat := 18446639255032668330
def w395 : Nat := 12297818387356754090
def w396 : Nat := 14757382064828104908
def w397 : Nat := 2459563668881416224
def w398 : Nat := 12249966911160360960
def w399 : Nat := 47851433246720160
def w400 : Nat := 18446740762289765628
def w401 : Nat := 18446744009285042160
def w402 : Nat := 16492674420480
def w403 : Nat := 57434965575208140
def w404 : Nat := 14757395207428033728
def w405 : Nat := 14757398557502525388
def w406 : Nat := 14699973539071577100
def w407 : Nat := 9259550953726576776
def w408 : Nat := 2314887738431644194
def w409 : Nat := 3038278428746457634
def w410 : Nat := 18429010931129319372
def w411 : Nat := 4539684500539454208
def w412 : Nat := 38430714538526856
def w413 : Nat := 3390945400458252
def w414 : Nat := 72056494543077120
def w415 : Nat := 18085043166569495280
def w416 : Nat := 18085032214402887930
def w417 : Nat := 17149969068787297792
def w418 : Nat := 66992066674950382
def w419 : Nat := 262705969688302
def w420 : Nat := 18384537154654240546
def w421 : Nat := 15924971278159633664
def w422 : Nat := 18394107449893519172
def w423 : Nat := 13474975696904305408
def w424 : Nat := 18446537661876225092
def w425 : Nat := 3617008641903833650
def w426 : Nat := 14757170082422194176
def w427 : Nat := 720586935663331840
def w428 : Nat := 2814792717434890
def w429 : Nat := 14738254668489084040
def w430 : Nat := 281105609588650
def w431 : Nat := 15982393049595305420
def w432 : Nat := 9857404096456984780
def w433 : Nat := 18446556061516125440
def w434 : Nat := 18422817605466914560
def w435 : Nat := 6125175870115086080
def w436 : Nat := 18374873400926579200
def w437 : Nat := 71776849222369450
def w438 : Nat := 15987159432502824140
def w439 : Nat := 9838338564826909900
def w440 : Nat := 17723336826295808240
def w441 : Nat := 18398892232440938240
def w442 : Nat := 12250071364765024000
def w443 : Nat := 18158790778715962368
def w444 : Nat := 70932776479359228
def w445 : Nat := 278159262022908
def w446 : Nat := 864704322795998208
def w447 : Nat := 3377751260921868
def w448 : Nat := 876173328588
def w449 : Nat := 18432387754677305088
def w450 : Nat := 18389322083230547712
def w451 : Nat := 18379188984066604800
def w452 : Nat := 17294102948594384640
def w453 : Nat := 6148820867675914240
def w454 : Nat := 18446744069414584320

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

def s1_T : Nat := 9114861777597660798
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s1_d_2 : List (List Nat) := [[w2,w6,w1],[w5,w3,w7],[w8,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w5,w3,w1],[w5,w3,w6,w1],[w9,w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 4 [8448]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 3 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 3) (nx := s1_x_3) (decHints s1_P 12 [205163978892336]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 9214505439794855904
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_1 : SliceProp true s2_R s2_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s2_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_s_2 : SliceProp true s2_R s2_T (17361641481138401520,5,[0,1,3],false) := mkSlice (w := 4) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,5,[0,1,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_2
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(2,[(2,1,2),(3,3,0)]),(1,[]),(0,[]),(2,[]),(0,[(3,0,2)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[],[0]],[5,6,7,8,9,10,11,12,13,14],[1,2,3,4,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384]
def s2_QM : List Nat := [2,4,8,16,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 11 11 31 10 5 32 36319351833633 1125899906842623 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[5,6,4,3,16,9,10,1,2,11,8,12,13,15,0,7],[14,26,28,18,19,31,32]]
def s2_d_3 : List (List Nat) := [[w10,w5,w3,w11],[w12,w5,w13,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [1851]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 2 = s2_d_3.length := rfl
def s2_d_4 : List (List Nat) := [[w14,w5,w3,w1,w11],[w5,w3,w1,w11,w15],[w16,w5,w3,w1,w11],[w17,w5,w3,w1,w11],[w12,w2,w3,w1,w11],[w12,w18,w3,w1,w11],[w19,w5,w3,w1,w11],[w12,w5,w20,w1,w11],[w12,w5,w21,w1,w11],[w22,w5,w3,w1,w11],[w22,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 2) (nx := s2_x_3) (decHints s2_P 19 [9765776673723131960,1978891]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
def s2_x_4 := toC16 s2_d_4
theorem s2_n_4 : 11 = s2_d_4.length := rfl
def s2_d_5 : List (List Nat) := [[w2,w5,w3,w1,w11],[w18,w5,w3,w1,w11],[w12,w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 11) (nx := s2_x_4) (decHints s2_P 73 [410303352385699842,318386280793244160,24488344739623465,11178541968718647360,4638754896820485035,417792]) s2_cfg s2_l_4 s2_n_4 rfl (by decide +kernel)
def s2_x_5 := toC16 s2_d_5
theorem s2_n_5 : 3 = s2_d_5.length := rfl
def s2_d_6 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 3) (nx := s2_x_5) (decHints s2_P 26 [121609353555935753,8464324701065745]) s2_cfg s2_l_5 s2_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 8536140394893047414
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16,32,64]
def s3_QM : List Nat := [1,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,1,3]]
def s3_d_1 : List (List Nat) := [[w5,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w5,w3,w24],[w25,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8602006544481023840
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[5,6,9,10,12],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [32,64,512,1024,4096]
def s4_QM : List Nat := [2,4,16,2048]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 5 4 16 69905 1048575 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [0]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 6221254864074593878
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,16]
def s5_QM : List Nat := [1,8,32]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 3 3 8 73 511 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,3,1,2,5]]
def s5_d_1 : List (List Nat) := [[w5,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w5,w3,w26],[w5,w26],[w27,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 3 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 3) (nx := s5_x_2) (decHints s5_P 5 [274960]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 6944656592455360608
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[5,6],[1,2,4,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [32,64]
def s6_QM : List Nat := [2,4,16,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,3,2]]
def s6_d_1 : List (List Nat) := [[w28,w29],[w25,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w28,w3,w1],[w25,w5,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 2) (nx := s6_x_2) (decHints s6_P 4 [4896]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 8391460049216894068
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32,64]
def s7_QM : List Nat := [1,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 4 2 4 85 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 8946537173095054376
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (17361641481138401520,3,[1,0,3],false) := mkSlice (w := 4) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (14757395258967641292,3,[2,0,3],false) := mkSlice (w := 2) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[1,2,0],false),(17361641481138401520,3,[1,0,3],false),(14757395258967641292,3,[2,0,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(3,3,1)]),(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(0,[(3,0,1)]),(3,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[1]],[3,5,10,12,14],[1,2,4,6,7,8,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,32,1024,4096,16384]
def s8_QM : List Nat := [2,4,16,64,128,256,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 7 7 127 5 7 128 270549121 34359738367 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[1,6,4,2,8,0,3,5,7,10,11,9]]
def s8_d_3 : List (List Nat) := [[w0,w5,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [5]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w2,w5,w3,w1,w11],[w4,w5,w3,w1,w11],[w5,w29,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 7 [24389168]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 23 [2381052768370114840,8623554817]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 17861548667754837984
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[5,6,9,10,12,15],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [32,64,512,1024,4096,32768]
def s9_QM : List Nat := [2,4,16,2048]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 15 6 4 16 1118481 16777215 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := []
def s9_d_4 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 15625477333024561368
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [2,4,32]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := []
def s10_d_2 : List (List Nat) := [[w5,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 8598628793220101972
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,4,8,9,13],[0,1,3,5,11])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [4,16,256,512,8192]
def s11_QM : List Nat := [1,2,8,32,2048]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 5 5 32 1082401 33554431 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3986872404974778196
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[2,4,6,8,10,13],[0,3,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,64,256,1024,8192]
def s12_QM : List Nat := [1,8,32,2048,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 63 6 6 64 1090785345 68719476735 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [36832]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 15564677810327967744
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,8,12),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[11,12,14],[3,6,8,9,10,13])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [2048,4096,16384]
def s13_QM : List Nat := [8,64,256,512,1024,8192]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 63 3 6 64 4161 262143 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 6294439474727901018
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[1,0,3],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2),(1,3,1)]),(0,[]),(1,[]),(0,[(1,0,2)]),(2,[]),(0,[(3,0,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,4,8,9,10,12],[0,5,7,11,13])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,16,256,512,1024,4096]
def s14_QM : List Nat := [1,32,128,2048,8192]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 6 6 31 7 5 32 1108378657 34359738367 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s14_d_3 : List (List Nat) := [[w5,w3,w31,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [4]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 1 = s14_d_3.length := rfl
def s14_d_4 : List (List Nat) := [[w18,w5,w3,w1,w11],[w5,w3,w1,w11,w32],[w12,w5,w3,w1,w11],[w33,w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 1) (nx := s14_x_3) (decHints s14_P 12 [106859325424928]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 18 [144282808268890592,4067934]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 8601728264959916616
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (57421771435671756,4,[0,2,4],false) := mkSlice (w := 2) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,5,[0,2,1,4],false) := mkSlice (w := 0) s15_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (280375465148160,4,[1,0,2],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (1095216660735,4,[0,2,1],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (723401728380766730,5,[1,3,4],false) := mkSlice (w := 1) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_9 : SliceProp true s15_R s15_T (12297641735351828480,3,[3,1,2],true) := mkSlice (w := 17) s15_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_10 : SliceProp true s15_R s15_T (17361641481138401520,4,[0,1,4,3],false) := mkSlice (w := 4) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_11 : SliceProp true s15_R s15_T (1085102592571150095,7,[1,3,0,4],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_12 : SliceProp true s15_R s15_T (187647121205930,3,[2,1,3],false) := mkSlice (w := 1) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_13 : SliceProp true s15_R s15_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_14 : SliceProp true s15_R s15_T (18446462603027742720,4,[3,1,2,0],true) := mkSlice (w := 16) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_15 : SliceProp true s15_R s15_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_16 : SliceProp true s15_R s15_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s15_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_17 : SliceProp true s15_R s15_T (868082074056920076,4,[3,0,4],false) := mkSlice (w := 2) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(1080880403494997760,4,[1,0,4],false),(57421771435671756,4,[0,2,4],false),(71777214294589695,5,[0,2,1,4],false),(280375465148160,4,[1,0,2],false),(14699973487531969536,4,[0,2,4],false),(1095216660735,4,[0,2,1],false),(281470681808895,6,[1,0,2,3],false),(3689348814741910323,5,[0,2,3,4],false),(723401728380766730,5,[1,3,4],false),(12297641735351828480,3,[3,1,2],true),(17361641481138401520,4,[0,1,4,3],false),(1085102592571150095,7,[1,3,0,4],false),(187647121205930,3,[2,1,3],false),(12297829382473034410,6,[2,1,4,3],false),(18446462603027742720,4,[3,1,2,0],true),(14757395258967641292,6,[0,3,2,4],false),(264913582878960,3,[0,1,3],false),(868082074056920076,4,[3,0,4],false)]
set_option maxRecDepth 16384 in
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_17
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,2)]),(5,[]),(6,[(0,0,1)]),(7,[]),(4,[(1,1,2)]),(8,[(3,0,1)]),(8,[(0,0,1)]),(3,[(0,0,1)]),(6,[(1,0,3),(0,0,1)]),(9,[]),(0,[]),(10,[]),(3,[(0,0,2)]),(11,[(0,0,2),(0,1,3)]),(12,[]),(13,[]),(8,[(3,1,2),(1,3,0)]),(8,[(0,1,2)]),(14,[]),(11,[]),(15,[(2,0,2),(1,2,3)]),(16,[]),(17,[]),(8,[(2,0,2),(3,3,1)]),(11,[(3,0,1),(0,1,3)]),(1,[(1,1,2)]),(8,[(3,0,2)]),(15,[(0,0,3)]),(5,[(0,0,2)]),(8,[(1,0,2)]),(15,[(1,0,3)]),(6,[]),(8,[(2,0,2)]),(15,[(2,0,3)]),(8,[(1,0,1)]),(15,[]),(8,[(2,0,2),(1,3,1)]),(8,[]),(15,[(1,2,3)]),(4,[(3,1,2)]),(6,[(3,0,1)]),(3,[(3,0,1)]),(6,[(3,0,1),(3,4,2)]),(8,[(0,0,2)]),(0,[(0,0,2)]),(8,[(3,1,2)]),(15,[(1,0,2)]),(11,[(3,1,3),(3,4,0)]),(15,[(2,0,2)]),(11,[(0,0,1),(1,0,3)]),(11,[(2,0,3),(3,4,1)]),(6,[(2,1,2)]),(6,[(0,1,2)]),(6,[(0,0,2)]),(8,[(1,1,2)]),(8,[(2,1,2)]),(11,[(2,0,3),(0,0,1)]),(8,[(2,0,1),(1,3,2)]),(8,[(3,0,1),(1,3,2)]),(5,[(3,0,2)]),(11,[(0,0,1),(3,4,2)]),(11,[(0,0,1)]),(11,[(2,0,1),(0,0,1)]),(8,[(3,0,1),(3,3,2)]),(5,[(0,1,2)]),(11,[(0,1,3)]),(11,[(0,0,2)]),(13,[(0,1,3)]),(13,[(2,1,3)]),(8,[(2,0,1)]),(11,[(2,1,3)]),(17,[(0,0,1)]),(17,[(3,0,1)]),(11,[(2,0,3)]),(11,[(0,0,1),(1,4,3)]),(11,[(0,0,1),(2,4,3)]),(11,[(0,0,3)]),(11,[(0,0,3),(3,4,1)]),(6,[(3,0,2)]),(11,[(0,1,3),(3,4,0)]),(11,[(2,1,3),(3,4,2)]),(11,[(2,1,3),(3,4,0)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,6,9,11,12,13,14,16,17,18,19,20,22,24,25,26,29,30],[0,1,2,4,5,7,8,10,15,21,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,64,512,2048,4096,8192,16384,65536,131072,262144,524288,1048576,4194304,16777216,33554432,67108864,536870912,1073741824]
def s15_QM : List Nat := [1,2,4,16,32,128,256,1024,32768,2097152,8388608,134217728,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 87 87 8191 18 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,2199291723780]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,18014398509481983]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[4,6,2,8,20,24,16,15,11,23,14,1,3,19,36,40],[9,42,27,26,7,10,43,66,56,53,0,51,39,37,55,61],[38,52,73,54,57,67,71,72,22,12,45,31,34,48,60,35],[50,59,28,32,74,78,89,70,81,90,58,87,5,92,101,49],[75,88,91,93,13,102,106,98,100,108,117,41,143,175,221,94],[95,96,97,104,21,107,110,111,114,115,116,119,125,132,147,177],[231,305,99,103,105,109,112,118,124,127,128,129,130,136,33,44],[46,148,149,165,168,188,200,201,202,206,207,275,278,284,294,302],[311,313,315,316,345,113,25,121,122,126,134,135,137,140,141,150],[151,157,159,161,162,163,164,166,169,171,172,176,182,192,195,196],[198,203,204,205,208,214,223,225,230,256,273,288,293,295,297,299],[308,309,310,314,318,323,324,325,330,331,346,348,355,362,17,120],[123,131,29,138,139,30,142,155,158,160,170,173,174,178,183,186],[187,189,191,193,197,209,211,215,219,220,229,248,249,250,251,252],[253,254,255,265,65,269,277,280,281,282,289,290,291,296,298,312],[317,319,321,327,332,333,343,344,349,353,356,357,395,579,604,133],[144,146,156,167,181,190,194,199,210,218,222]]
def s15_d_3 : List (List Nat) := [[w34,w5,w35,w36],[w37,w5,w35,w38],[w39,w5,w35,w40],[w41,w5,w35,w40],[w42,w3,w43,w38],[w42,w3,w44,w38],[w45,w5,w35,w46],[w47,w5,w35,w40]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 8 = s15_d_3.length := rfl
def s15_d_4_0 : List (List Nat) := [[w5,w3,w15,w35,w36],[w34,w5,w1,w48,w36],[w49,w2,w1,w50,w36],[w2,w5,w50,w35,w36],[w51,w3,w11,w36,w52],[w5,w53,w11,w35,w36],[w49,w34,w2,w1,w38],[w34,w2,w5,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_0 : LevelN true s15_T 4 s15_d_4_0 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 2 [57359]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_1 : List (List Nat) := [[w54,w5,w50,w35,w38],[w55,w5,w50,w35,w38],[w56,w57,w5,w1,w38],[w39,w5,w1,w48,w40],[w5,w3,w11,w35,w40],[w5,w58,w50,w35,w38],[w39,w5,w58,w35,w38],[w5,w58,w59,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_1 : LevelN true s15_T 4 s15_d_4_1 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 3 [15455759]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_2 : List (List Nat) := [[w41,w5,w1,w48,w40],[w41,w5,w58,w35,w38],[w5,w58,w11,w35,w40],[w5,w3,w43,w35,w38],[w42,w3,w24,w50,w38],[w60,w1,w61,w11,w38],[w5,w62,w3,w35,w38],[w5,w62,w63,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_2 : LevelN true s15_T 4 s15_d_4_2 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 4 [485181296365]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_3 : List (List Nat) := [[w39,w42,w3,w24,w38],[w5,w64,w1,w65,w38],[w66,w5,w1,w65,w38],[w67,w3,w24,w68,w38],[w69,w42,w3,w11,w38],[w9,w70,w3,w11,w38],[w5,w71,w72,w50,w38],[w73,w5,w3,w1,w11]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_3 : LevelN true s15_T 4 s15_d_4_3 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 1 [251]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_4 : List (List Nat) := [[w74,w51,w5,w1,w38],[w5,w3,w75,w1,w38],[w42,w3,w50,w76,w38],[w5,w77,w50,w35,w38],[w5,w3,w44,w35,w38],[w5,w78,w50,w35,w38],[w79,w5,w50,w35,w38],[w80,w5,w50,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_4 : LevelN true s15_T 4 s15_d_4_4 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 2 [2159119]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_5 : List (List Nat) := [[w45,w5,w53,w35,w38],[w5,w53,w50,w35,w46],[w60,w81,w1,w82,w38],[w39,w83,w5,w1,w38],[w39,w84,w5,w35,w38],[w39,w42,w3,w76,w38],[w5,w3,w85,w35,w38],[w39,w5,w77,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_5 : LevelN true s15_T 4 s15_d_4_5 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 4 [13014011017231]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4_6 : List (List Nat) := [[w5,w86,w3,w1,w38],[w87,w42,w3,w11,w38],[w42,w3,w11,w76,w88],[w5,w77,w59,w35,w38],[w47,w5,w77,w35,w38],[w5,w77,w11,w35,w40],[w5,w77,w11,w35,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4_6 : LevelN true s15_T 4 s15_d_4_6 := levelStep_fast (nl := 8) (nx := s15_x_3) (decHints s15_P 2 [4322335]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_d_4 : List (List Nat) := ((s15_d_4_0 ++ (s15_d_4_1 ++ s15_d_4_2)) ++ ((s15_d_4_3 ++ s15_d_4_4) ++ (s15_d_4_5 ++ s15_d_4_6)))
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := (LevelN_append (LevelN_append s15_l_4_0 (LevelN_append s15_l_4_1 s15_l_4_2)) (LevelN_append (LevelN_append s15_l_4_3 s15_l_4_4) (LevelN_append s15_l_4_5 s15_l_4_6)))
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 55 = s15_d_4.length := rfl
def s15_d_5_0 : List (List Nat) := [[w5,w3,w1,w48,w15,w36],[w49,w2,w3,w1,w15,w38],[w2,w5,w3,w15,w35,w38],[w17,w2,w51,w3,w1,w38],[w34,w5,w1,w11,w38,w36],[w2,w5,w1,w48,w50,w36],[w2,w89,w3,w1,w11,w36],[w49,w2,w3,w1,w11,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_0 : LevelN true s15_T 5 s15_d_5_0 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 12 [1081059280295079951,815737430262]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_1 : List (List Nat) := [[w2,w5,w3,w11,w35,w36],[w51,w3,w1,w11,w38,w36],[w5,w3,w11,w90,w36,w52],[w5,w3,w1,w11,w91,w38],[w5,w3,w92,w1,w11,w36],[w49,w5,w3,w1,w11,w36],[w5,w3,w1,w11,w35,w36],[w5,w3,w11,w35,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_1 : LevelN true s15_T 5 s15_d_5_1 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 14 [13190886073323024399,6562010803601477433,91]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_2 : List (List Nat) := [[w93,w5,w3,w1,w11,w36],[w5,w3,w1,w94,w11,w36],[w5,w3,w1,w11,w95,w38],[w96,w51,w3,w1,w11,w38],[w2,w97,w5,w1,w11,w38],[w2,w18,w5,w1,w82,w38],[w98,w2,w5,w1,w11,w38],[w34,w2,w5,w1,w48,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_2 : LevelN true s15_T 5 s15_d_5_2 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 10 [4753566315757703203]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_3 : List (List Nat) := [[w99,w34,w2,w5,w1,w38],[w2,w51,w1,w50,w38],[w100,w5,w1,w11,w50,w38],[w2,w5,w1,w11,w101,w38],[w49,w2,w5,w1,w50,w38],[w49,w2,w1,w50,w38],[w2,w5,w1,w50,w35,w38],[w2,w5,w50,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_3 : LevelN true s15_T 5 s15_d_5_3 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 25 [9293454822110399155,2259499945559047435,40812592248254644]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_4 : List (List Nat) := [[w2,w102,w5,w1,w50,w38],[w103,w100,w5,w1,w11,w38],[w56,w5,w1,w82,w38],[w2,w57,w5,w1,w82,w38],[w2,w5,w1,w11,w104,w38],[w105,w106,w5,w1,w11,w38],[w105,w2,w51,w1,w11,w38],[w107,w2,w51,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_4 : LevelN true s15_T 5 s15_d_5_4 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 15 [2234061394505904138,7]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_5 : List (List Nat) := [[w2,w51,w3,w11,w38,w52],[w108,w5,w3,w1,w11,w52],[w55,w5,w3,w1,w11,w38],[w54,w5,w3,w11,w35,w38],[w55,w5,w3,w11,w35,w38],[w2,w5,w53,w11,w35,w38],[w109,w5,w3,w1,w11,w38],[w2,w110,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_5 : LevelN true s15_T 5 s15_d_5_5 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 17 [2240300786439341839,2381825925142962677,135391]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_6 : List (List Nat) := [[w103,w5,w111,w1,w11,w38],[w112,w5,w1,w113,w82,w38],[w5,w114,w3,w11,w35,w38],[w39,w5,w1,w11,w38,w40],[w5,w3,w1,w48,w11,w40],[w5,w58,w1,w48,w50,w38],[w39,w5,w58,w1,w48,w38],[w99,w39,w5,w58,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_6 : LevelN true s15_T 5 s15_d_5_6 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 10 [4399861787885892282,53541903]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_7 : List (List Nat) := [[w5,w58,w1,w115,w11,w38],[w5,w58,w116,w1,w11,w38],[w5,w3,w1,w11,w117,w38],[w5,w58,w3,w11,w35,w38],[w5,w118,w3,w1,w11,w38],[w5,w58,w1,w48,w59,w38],[w41,w5,w1,w11,w38,w40],[w41,w5,w58,w1,w48,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_7 : LevelN true s15_T 5 s15_d_5_7 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 15 [302019416289125812,585330458967063055]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_8 : List (List Nat) := [[w99,w41,w5,w58,w1,w38],[w5,w58,w1,w48,w11,w40],[w5,w58,w1,w119,w11,w38],[w5,w120,w58,w1,w11,w38],[w121,w122,w5,w58,w1,w11],[w5,w58,w1,w11,w117,w38],[w5,w58,w11,w35,w38],[w123,w5,w58,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_8 : LevelN true s15_T 5 s15_d_5_8 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 9 [10590249299997590259,2882347]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_9 : List (List Nat) := [[w5,w58,w124,w1,w11,w38],[w5,w58,w118,w1,w11,w38],[w5,w118,w1,w11,w38],[w5,w125,w1,w126,w11,w38],[w5,w125,w1,w61,w11,w38],[w5,w3,w1,w43,w48,w38],[w5,w3,w24,w50,w35,w38],[w127,w5,w3,w1,w50,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_9 : LevelN true s15_T 5 s15_d_5_9 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 12 [11671939419357755679,2592834174223]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_10 : List (List Nat) := [[w128,w60,w3,w24,w11,w38],[w105,w60,w1,w24,w11,w38],[w129,w60,w3,w1,w11,w38],[w5,w130,w62,w3,w1,w38],[w105,w5,w62,w1,w11,w38],[w5,w62,w3,w1,w48,w38],[w99,w5,w62,w3,w1,w38],[w39,w5,w1,w61,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_10 : LevelN true s15_T 5 s15_d_5_10 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 12 [18027821003869774066,921521]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_11 : List (List Nat) := [[w39,w5,w3,w24,w35,w38],[w127,w39,w5,w3,w1,w38],[w39,w5,w63,w1,w24,w38],[w39,w5,w3,w1,w131,w38],[w5,w3,w1,w65,w38],[w132,w5,w3,w1,w11,w38],[w5,w3,w24,w68,w133,w38],[w132,w5,w3,w1,w68,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_11 : LevelN true s15_T 5 s15_d_5_11 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 26 [17339521781276320498,5742924773539906481,146227196426]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_12 : List (List Nat) := [[w132,w5,w3,w1,w38],[w5,w3,w1,w134,w38],[w135,w5,w3,w1,w38],[w42,w3,w24,w11,w38],[w5,w136,w1,w11,w38],[w137,w3,w138,w11,w38],[w5,w139,w3,w138,w11,w38],[w5,w3,w1,w11,w140,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_12 : LevelN true s15_T 5 s15_d_5_12 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 22 [7362220381391819178,3139557280475904543,137]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_13 : List (List Nat) := [[w141,w5,w3,w1,w11,w38],[w142,w60,w3,w1,w11,w38],[w9,w5,w125,w11,w143,w52],[w9,w5,w3,w11,w101,w38],[w144,w5,w3,w1,w50,w38],[w9,w5,w3,w50,w35,w38],[w9,w60,w3,w145,w11,w38],[w105,w9,w60,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_13 : LevelN true s15_T 5 s15_d_5_13 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 4 [1028946]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_14 : List (List Nat) := [[w9,w60,w3,w11,w38,w52],[w99,w9,w39,w5,w3,w52],[w144,w39,w5,w3,w1,w38],[w9,w39,w5,w3,w35,w38],[w146,w39,w5,w3,w1,w38],[w9,w39,w5,w63,w1,w38],[w9,w39,w5,w3,w147,w38],[w148,w5,w3,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_14 : LevelN true s15_T 5 s15_d_5_14 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 2 [11861791]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_15 : List (List Nat) := [[w148,w5,w3,w1,w68,w38],[w149,w5,w3,w1,w68,w38],[w9,w5,w150,w11,w52],[w5,w151,w1,w72,w50,w38],[w5,w3,w72,w50,w38,w52],[w5,w3,w1,w152,w11,w38],[w5,w71,w3,w72,w11,w38],[w5,w153,w3,w1,w11,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_15 : LevelN true s15_T 5 s15_d_5_15 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 17 [13038226266453412727,17878779314627459359,240]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_16 : List (List Nat) := [[w5,w3,w1,w113,w11,w154],[w5,w71,w3,w1,w11,w154],[w155,w5,w3,w1,w11,w38],[w156,w5,w3,w1,w50,w38],[w18,w5,w71,w1,w50,w38],[w18,w5,w3,w1,w101,w38],[w97,w5,w3,w1,w82,w38],[w157,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_16 : LevelN true s15_T 5 s15_d_5_16 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 7 [1114603778288]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_17 : List (List Nat) := [[w158,w18,w3,w1,w11,w38],[w5,w3,w159,w1,w11,w38],[w105,w39,w5,w1,w160,w38],[w5,w3,w1,w160,w68,w38],[w161,w5,w3,w1,w11,w38],[w105,w98,w39,w5,w1,w38],[w39,w5,w3,w1,w162,w38],[w12,w5,w3,w163,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_17 : LevelN true s15_T 5 s15_d_5_17 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 9 [1493039786096]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_18 : List (List Nat) := [[w98,w5,w3,w1,w68,w38],[w5,w3,w164,w1,w11,w38],[w5,w3,w165,w1,w11,w38],[w166,w60,w3,w1,w11,w167],[w5,w3,w1,w138,w168,w38],[w5,w3,w1,w138,w169,w38],[w5,w170,w1,w11,w38],[w171,w3,w1,w138,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_18 : LevelN true s15_T 5 s15_d_5_18 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 2 [35]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_19 : List (List Nat) := [[w51,w153,w3,w1,w11,w38],[w172,w5,w3,w1,w11,w38],[w5,w3,w1,w138,w173,w38],[w174,w5,w3,w1,w138,w38],[w5,w3,w175,w1,w11,w38],[w60,w3,w1,w138,w11,w38],[w5,w176,w3,w1,w11,w38],[w5,w3,w1,w138,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_19 : LevelN true s15_T 5 s15_d_5_19 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 5 [132352]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_20 : List (List Nat) := [[w5,w3,w1,w138,w68,w38],[w5,w71,w3,w138,w11,w38],[w5,w3,w1,w177,w38],[w178,w60,w3,w1,w179,w38],[w178,w180,w3,w1,w11,w181],[w178,w182,w180,w3,w1,w11],[w178,w183,w3,w1,w11,w38],[w178,w60,w3,w1,w11,w184]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_20 : LevelN true s15_T 5 s15_d_5_20 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 2 [8]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_21 : List (List Nat) := [[w39,w5,w3,w1,w185,w38],[w178,w39,w51,w3,w1,w38],[w178,w51,w3,w1,w11,w186],[w187,w5,w3,w1,w11,w181],[w188,w182,w5,w3,w1,w11],[w180,w5,w3,w189,w11,w38],[w99,w5,w3,w1,w11,w190],[w5,w3,w1,w11,w191,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_21 : LevelN true s15_T 5 s15_d_5_21 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 4 [33222017776]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_22 : List (List Nat) := [[w192,w5,w3,w11,w35,w38],[w193,w5,w3,w1,w11,w38],[w192,w102,w3,w1,w11,w38],[w5,w3,w194,w1,w11,w38],[w183,w5,w3,w11,w38,w52],[w195,w5,w3,w1,w11,w38],[w196,w5,w3,w1,w11,w38],[w197,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_22 : LevelN true s15_T 5 s15_d_5_22 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 7 [1434523056]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_23 : List (List Nat) := [[w198,w137,w3,w1,w11,w38],[w198,w5,w71,w1,w11,w38],[w199,w51,w5,w1,w50,w38],[w5,w71,w1,w200,w50,w38],[w201,w5,w1,w11,w50,w38],[w202,w5,w3,w1,w11,w38],[w5,w3,w1,w203,w50,w38],[w42,w5,w3,w1,w50,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_23 : LevelN true s15_T 5 s15_d_5_23 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 10 [17452731930678069648,161]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_24 : List (List Nat) := [[w5,w53,w1,w50,w35,w38],[w42,w5,w3,w50,w35,w38],[w5,w3,w50,w35,w76,w38],[w144,w5,w3,w50,w35,w38],[w204,w5,w3,w50,w35,w38],[w5,w53,w50,w35,w38],[w205,w102,w5,w1,w50,w38],[w206,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_24 : LevelN true s15_T 5 s15_d_5_24 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 23 [15347229337455015199,3412553095420677979,6582868349889237489,376623]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_25 : List (List Nat) := [[w105,w60,w207,w1,w11,w38],[w105,w60,w81,w1,w11,w38],[w105,w60,w5,w1,w82,w38],[w60,w5,w1,w82,w38],[w208,w5,w3,w1,w11,w38],[w70,w5,w3,w1,w11,w38],[w39,w5,w207,w1,w82,w38],[w39,w81,w5,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_25 : LevelN true s15_T 5 s15_d_5_25 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 21 [1134821206817615935,17298802196886126864,3]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_26 : List (List Nat) := [[w39,w5,w1,w113,w82,w38],[w105,w39,w57,w5,w1,w38],[w105,w209,w39,w5,w1,w38],[w105,w39,w5,w1,w104,w38],[w105,w39,w51,w5,w1,w38],[w39,w107,w51,w5,w1,w38],[w39,w51,w5,w3,w38,w52],[w5,w3,w163,w90,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_26 : LevelN true s15_T 5 s15_d_5_26 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 11 [13452536796377362705,1461]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_27 : List (List Nat) := [[w210,w5,w3,w1,w11,w38],[w39,w5,w3,w1,w203,w38],[w39,w42,w5,w3,w1,w38],[w39,w42,w5,w3,w35,w38],[w39,w5,w3,w35,w76,w38],[w144,w39,w5,w3,w35,w38],[w39,w204,w5,w3,w35,w38],[w39,w5,w3,w1,w211,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_27 : LevelN true s15_T 5 s15_d_5_27 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 18 [8716311753080864037,6626187236737164017,196703]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_28 : List (List Nat) := [[w57,w207,w3,w1,w11,w38],[w57,w207,w3,w1,w82,w38],[w212,w207,w3,w1,w11,w38],[w212,w207,w3,w1,w68,w38],[w158,w81,w3,w1,w11,w38],[w57,w81,w3,w1,w11,w38],[w57,w81,w3,w1,w82,w38],[w212,w81,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_28 : LevelN true s15_T 5 s15_d_5_28 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 5 [340053]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_29 : List (List Nat) := [[w212,w81,w3,w1,w68,w38],[w81,w5,w3,w213,w11,w38],[w214,w5,w3,w1,w11,w38],[w158,w5,w3,w1,w82,w38],[w5,w3,w215,w113,w82,w38],[w209,w5,w3,w113,w82,w38],[w5,w3,w216,w1,w82,w38],[w158,w5,w3,w1,w68,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_29 : LevelN true s15_T 5 s15_d_5_29 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 9 [6728257570]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_30 : List (List Nat) := [[w5,w3,w113,w68,w133,w38],[w5,w3,w1,w113,w11,w181],[w158,w5,w3,w1,w11,w181],[w212,w5,w3,w1,w82,w38],[w57,w5,w3,w1,w68,w38],[w5,w3,w1,w82,w133,w38],[w209,w5,w3,w1,w68,w38],[w217,w5,w3,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_30 : LevelN true s15_T 5 s15_d_5_30 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 12 [21097727864914]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_31 : List (List Nat) := [[w205,w57,w5,w1,w82,w38],[w67,w5,w3,w1,w11,w38],[w51,w5,w3,w1,w68,w38],[w5,w3,w1,w218,w68,w38],[w67,w5,w3,w1,w68,w38],[w219,w5,w3,w1,w11,w38],[w83,w5,w3,w1,w11,w38],[w220,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_31 : LevelN true s15_T 5 s15_d_5_31 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 17 [2240868578220252928,20918317]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_32 : List (List Nat) := [[w51,w5,w3,w11,w186,w52],[w51,w5,w3,w200,w38,w52],[w201,w137,w3,w1,w11,w38],[w221,w137,w3,w1,w11,w38],[w137,w5,w150,w1,w11,w52],[w222,w137,w3,w1,w11,w38],[w223,w137,w3,w1,w11,w38],[w137,w5,w224,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_32 : LevelN true s15_T 5 s15_d_5_32 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 13 [7302902953010388097,7]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_33 : List (List Nat) := [[w137,w5,w225,w1,w11,w38],[w226,w5,w71,w1,w11,w38],[w226,w5,w1,w11,w38],[w227,w5,w3,w1,w38],[w89,w5,w3,w228,w11,w38],[w84,w5,w3,w11,w35,w38],[w42,w5,w3,w11,w35,w229],[w42,w3,w11,w76,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_33 : LevelN true s15_T 5 s15_d_5_33 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 20 [2593441616922119063,6854023640211701190,2843313]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_34 : List (List Nat) := [[w42,w5,w3,w11,w35,w88],[w5,w77,w3,w11,w35,w38],[w5,w77,w11,w35,w38],[w5,w3,w11,w35,w76,w88],[w5,w78,w3,w11,w35,w38],[w144,w5,w3,w11,w35,w88],[w79,w5,w3,w11,w35,w38],[w204,w5,w3,w11,w35,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_34 : LevelN true s15_T 5 s15_d_5_34 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 28 [15344171790663807323,6857616611386916687,3397321275919954611,663086887019965]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_d_5_35 : List (List Nat) := [[w80,w5,w3,w11,w35,w38],[w5,w53,w3,w230,w35,w38],[w5,w53,w3,w11,w35,w46],[w231,w5,w3,w11,w35,w38],[w110,w5,w3,w1,w11,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5_35 : LevelN true s15_T 5 s15_d_5_35 := levelStep_fast (nl := 55) (nx := s15_x_4) (decHints s15_P 10 [1913848470991220303,24367]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := (((((s15_d_5_0 ++ s15_d_5_1) ++ (s15_d_5_2 ++ s15_d_5_3)) ++ ((s15_d_5_4 ++ s15_d_5_5) ++ (s15_d_5_6 ++ (s15_d_5_7 ++ s15_d_5_8)))) ++ (((s15_d_5_9 ++ s15_d_5_10) ++ (s15_d_5_11 ++ s15_d_5_12)) ++ ((s15_d_5_13 ++ s15_d_5_14) ++ (s15_d_5_15 ++ (s15_d_5_16 ++ s15_d_5_17))))) ++ ((((s15_d_5_18 ++ s15_d_5_19) ++ (s15_d_5_20 ++ s15_d_5_21)) ++ ((s15_d_5_22 ++ s15_d_5_23) ++ (s15_d_5_24 ++ (s15_d_5_25 ++ s15_d_5_26)))) ++ (((s15_d_5_27 ++ s15_d_5_28) ++ (s15_d_5_29 ++ s15_d_5_30)) ++ ((s15_d_5_31 ++ s15_d_5_32) ++ (s15_d_5_33 ++ (s15_d_5_34 ++ s15_d_5_35))))))
set_option maxRecDepth 16384 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_0 s15_l_5_1) (LevelN_append s15_l_5_2 s15_l_5_3)) (LevelN_append (LevelN_append s15_l_5_4 s15_l_5_5) (LevelN_append s15_l_5_6 (LevelN_append s15_l_5_7 s15_l_5_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_9 s15_l_5_10) (LevelN_append s15_l_5_11 s15_l_5_12)) (LevelN_append (LevelN_append s15_l_5_13 s15_l_5_14) (LevelN_append s15_l_5_15 (LevelN_append s15_l_5_16 s15_l_5_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_5_18 s15_l_5_19) (LevelN_append s15_l_5_20 s15_l_5_21)) (LevelN_append (LevelN_append s15_l_5_22 s15_l_5_23) (LevelN_append s15_l_5_24 (LevelN_append s15_l_5_25 s15_l_5_26)))) (LevelN_append (LevelN_append (LevelN_append s15_l_5_27 s15_l_5_28) (LevelN_append s15_l_5_29 s15_l_5_30)) (LevelN_append (LevelN_append s15_l_5_31 s15_l_5_32) (LevelN_append s15_l_5_33 (LevelN_append s15_l_5_34 s15_l_5_35))))))
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 285 = s15_d_5.length := by decide +kernel
def s15_d_6_0 : List (List Nat) := [[w5,w3,w1,w232,w11,w15,w38],[w17,w5,w3,w1,w232,w11,w38],[w5,w3,w1,w232,w11,w38,w36],[w2,w5,w1,w232,w11,w50,w38],[w2,w5,w1,w232,w11,w38,w143],[w2,w5,w3,w1,w11,w38,w233],[w234,w2,w5,w3,w1,w11,w38],[w5,w3,w1,w235,w232,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_0 : LevelN true s15_T 6 s15_d_6_0 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 55 [2330721817863435907,12778552293271282480,9440685049042176906,10705444628124725]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_1 : List (List Nat) := [[w236,w5,w3,w1,w232,w11,w38],[w5,w3,w1,w11,w38,w233],[w234,w5,w3,w1,w11,w38],[w5,w3,w1,w232,w11,w38,w88],[w121,w5,w3,w1,w232,w11,w38],[w5,w3,w1,w11,w38,w237],[w238,w5,w3,w1,w11,w38,w88],[w121,w238,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_1 : LevelN true s15_T 6 s15_d_6_1 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 97 [4631464050879238066,6027321983845426784,7397837625573455157,11541066845666676778,6221265695392699561,12830758855990483126,103201]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_2 : List (List Nat) := [[w5,w3,w1,w239,w11,w38],[w5,w3,w1,w11,w15,w38,w36],[w2,w18,w5,w3,w1,w15,w38],[w240,w2,w5,w3,w1,w15,w38],[w241,w2,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w48,w15,w38],[w242,w2,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w15,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_2 : LevelN true s15_T 6 s15_d_6_2 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 82 [3324592566737850504,12685233814283571729,3688645044838861721,1090776433181536434,3606041694188925360,792835234136297520,42958184987]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_3 : List (List Nat) := [[w5,w3,w1,w11,w243],[w2,w5,w3,w1,w244,w11,w38],[w2,w5,w3,w1,w11,w38,w245],[w17,w5,w3,w1,w11,w38,w36],[w12,w17,w2,w5,w3,w1,w38],[w17,w2,w5,w3,w1,w90,w38],[w99,w17,w2,w5,w3,w1,w38],[w5,w3,w1,w244,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_3 : LevelN true s15_T 6 s15_d_6_3 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 85 [15999769546715984352,8863934725234915735,3674994402628046896,9305179824495507,6918426498910249010,1233458739288243115,31532370]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_4 : List (List Nat) := [[w12,w17,w5,w3,w1,w38],[w17,w5,w3,w1,w90,w38],[w2,w246,w5,w3,w1,w11,w36],[w178,w2,w5,w3,w1,w11,w36],[w2,w5,w1,w11,w50,w38,w36],[w2,w5,w3,w1,w11,w36,w52],[w247,w2,w5,w3,w1,w11,w36],[w248,w2,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_4 : LevelN true s15_T 6 s15_d_6_4 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 74 [2315414260802396704,12692641422759827490,16362474721043881482,1876312959516471553,11184603053927840307,126215500881]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_5 : List (List Nat) := [[w2,w5,w3,w1,w48,w11,w36],[w121,w2,w5,w3,w1,w11,w36],[w18,w5,w3,w1,w11,w38,w36],[w12,w5,w3,w1,w11,w38,w36],[w246,w5,w3,w1,w11,w36],[w178,w5,w3,w1,w11,w36],[w5,w3,w1,w11,w90,w38,w36],[w240,w5,w3,w1,w11,w38,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_5 : LevelN true s15_T 6 s15_d_6_5 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 83 [2374313932181475123,1957141259037652255,725097800383930528,10685540651197741458,3765872377491331386,13195350346366010517,515989378159087513]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_6 : List (List Nat) := [[w5,w3,w1,w11,w36,w52],[w247,w5,w3,w1,w11,w36],[w248,w5,w3,w1,w11,w38,w36],[w248,w5,w3,w1,w11,w38],[w5,w3,w1,w48,w11,w36],[w121,w5,w3,w1,w11,w36],[w5,w3,w1,w249,w11,w38,w36],[w250,w5,w3,w1,w11,w38,w36]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_6 : LevelN true s15_T 6 s15_d_6_6 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 128 [17956857852184312746,1106647026958146929,13372086529710969745,8598812148465602809,3459744472507175835,11211331198689215078,11182702921772121359,10413159863977359887,4159522990730750217,11025827355672838912,9934958965970]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_7 : List (List Nat) := [[w81,w5,w3,w1,w11,w38],[w5,w3,w1,w251,w11,w38],[w5,w3,w1,w168,w38],[w5,w3,w1,w169,w38],[w5,w3,w1,w11,w38,w36],[w96,w18,w5,w3,w1,w11,w38],[w96,w12,w5,w3,w1,w11,w38],[w96,w5,w3,w1,w11,w90,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_7 : LevelN true s15_T 6 s15_d_6_7 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 138 [297240145494541107,3699235155036681024,6441590037505332051,15999769546715984352,12095117317896173975,2441828553858093538,3693022725118484766,187381341501326340,2452695019707052802,1122223153384636928,377771]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_8 : List (List Nat) := [[w96,w240,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w189,w11,w38],[w178,w252,w2,w5,w3,w1,w11],[w252,w2,w5,w3,w1,w11,w52],[w121,w252,w2,w5,w3,w1,w11],[w2,w5,w3,w1,w11,w38,w154],[w2,w18,w5,w1,w50,w38],[w105,w2,w18,w5,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_8 : LevelN true s15_T 6 s15_d_6_8 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 70 [940467618008015730,10417270019096523523,12682701918863310608,18127254447523365050,12288128703111628027,43805659421188596]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_9 : List (List Nat) := [[w2,w18,w5,w3,w1,w38,w88],[w2,w5,w3,w1,w11,w38,w253],[w178,w12,w2,w3,w1,w11,w38],[w12,w2,w5,w1,w50,w38],[w105,w12,w2,w5,w1,w11,w38],[w121,w12,w2,w5,w3,w1,w38],[w178,w2,w5,w1,w11,w50,w38],[w178,w103,w2,w5,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_9 : LevelN true s15_T 6 s15_d_6_9 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 65 [806146197635572752,3319065721194998800,70926242476003076,304608289191947268,14028724940868530481,262846]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_10 : List (List Nat) := [[w34,w2,w5,w1,w11,w38],[w2,w5,w1,w50,w90,w38],[w240,w2,w5,w1,w50,w38],[w2,w5,w1,w11,w50,w38,w52],[w2,w5,w1,w48,w50,w38],[w99,w2,w5,w1,w50,w38],[w254,w2,w5,w1,w11,w38],[w2,w5,w1,w11,w38,w255]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_10 : LevelN true s15_T 6 s15_d_6_10 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 163 [12685130538076880896,2242417917440492346,2017665618647499259,13744998157496922864,18089608442263121927,9803117034602367744,945650420102767859,13334913239970951936,860468037636190384,216184464456334383,2233797523461353519,9532691733238512396,12316396179106574504,11838452567145226250,65046764]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_11 : List (List Nat) := [[w103,w2,w5,w1,w11,w38,w52],[w256,w2,w5,w1,w11,w38],[w2,w5,w1,w11,w143,w52],[w247,w2,w5,w1,w11,w143],[w257,w2,w5,w1,w11,w38],[w2,w5,w1,w11,w82,w38],[w2,w5,w1,w82,w38],[w105,w2,w5,w1,w11,w90,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_11 : LevelN true s15_T 6 s15_d_6_11 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 155 [613615468811432097,1564352918115583040,12153064043144192209,12230008794498443899,2198516041672800698,36033195345509243,3461596579554340355,11533172201302798336,652740509562895168,5706065001371185162,59947581475331644,10446855523466719978,3400596994359167247,660221]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_12 : List (List Nat) := [[w105,w240,w2,w5,w1,w11,w38],[w106,w2,w5,w3,w1,w11,w38],[w106,w5,w3,w1,w11,w38],[w2,w51,w3,w1,w11,w38],[w2,w5,w3,w11,w90,w38,w52],[w258,w2,w5,w3,w1,w11,w38],[w2,w259,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w11,w38,w260]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_12 : LevelN true s15_T 6 s15_d_6_12 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 83 [2697097624921248763,15199648852184748626,17735154441971073760,805862896523280560,17391613008463081216,10498747645774983537,4845613247231004723,48]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_13 : List (List Nat) := [[w261,w5,w3,w1,w11,w38,w52],[w100,w2,w5,w3,w1,w11,w38],[w100,w5,w3,w1,w11,w38,w52],[w100,w5,w3,w1,w11,w38],[w2,w5,w71,w1,w11,w38,w52],[w262,w2,w5,w1,w11,w38,w52],[w2,w5,w3,w1,w11,w52,w88],[w99,w2,w5,w3,w1,w11,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_13 : LevelN true s15_T 6 s15_d_6_13 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 59 [306424343022931221,3842450101399535620,3934081504921980173,2247167028260059144,263281595]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_14 : List (List Nat) := [[w2,w263,w5,w3,w1,w11,w38],[w263,w5,w3,w1,w11,w38],[w2,w89,w3,w1,w11,w38],[w247,w2,w5,w3,w1,w11,w88],[w2,w5,w3,w1,w11,w264,w38],[w5,w3,w1,w11,w264,w38],[w49,w2,w5,w3,w1,w11,w38],[w49,w2,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_14 : LevelN true s15_T 6 s15_d_6_14 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 121 [7373518765931364417,9800115385982386213,12682894782070067558,1665940354056625026,2604241807412045752,2315698138125591909,16281272079682247472,1090120355411001858,16194312707664584886,3267315001717232]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_15 : List (List Nat) := [[w2,w5,w3,w1,w11,w35,w38],[w2,w5,w3,w11,w35,w38],[w265,w2,w5,w3,w1,w11,w38],[w2,w266,w5,w3,w1,w11,w38],[w2,w266,w3,w1,w11,w38],[w267,w2,w5,w3,w1,w11,w38],[w2,w268,w5,w3,w1,w11,w38],[w2,w269,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_15 : LevelN true s15_T 6 s15_d_6_15 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 97 [1373320755246757479,6582859613697347807,2356985374096632619,17993322067984258034,3124191007048702880,802468325487479563,3666002528540793611,18131492756924280330,3747834024332337632,50438178]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_16 : List (List Nat) := [[w2,w5,w3,w1,w94,w11,w38],[w2,w108,w5,w3,w1,w11,w38],[w108,w5,w3,w1,w11,w38],[w2,w102,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w147,w11,w38],[w247,w5,w3,w7,w11,w38],[w5,w3,w1,w11,w38,w270],[w246,w5,w3,w1,w11,w271]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_16 : LevelN true s15_T 6 s15_d_6_16 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 120 [238496270296871779,2694929574487392944,2164295365509194240,212515042099146651,28911636828943203,7545700011546273286,13349587845338364262,10837514162331125301,43181145961161307,18431872970]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_17 : List (List Nat) := [[w178,w5,w3,w1,w11,w271],[w5,w3,w1,w11,w271,w52],[w247,w5,w3,w1,w11,w271],[w272,w5,w3,w1,w11,w38,w271],[w272,w5,w3,w1,w11,w38],[w112,w273,w5,w1,w11,w38],[w112,w5,w153,w1,w11,w38],[w178,w103,w112,w5,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_17 : LevelN true s15_T 6 s15_d_6_17 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 131 [5783747860852902313,42935522043794505,412527663204644281,43065864648414464,8896744058359217019,7363388879411964240,4582003032635809794,4048738131744307380,9439713294211362816,2835456]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_18 : List (List Nat) := [[w103,w112,w5,w1,w11,w38,w52],[w105,w274,w5,w1,w11,w38],[w105,w112,w5,w1,w113,w11,w38],[w105,w112,w5,w1,w82,w38],[w112,w5,w1,w82,w38],[w105,w112,w5,w1,w68,w38],[w5,w3,w111,w1,w11,w38,w52],[w5,w3,w111,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_18 : LevelN true s15_T 6 s15_d_6_18 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 113 [14534444307188490,11746367647528259891,224620338324173731,142428519525253376,18060911278752931338,3316851896831041619,4895991070718026035,12709082295075437379,144155944458828709,6625373359372087381,91]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_19 : List (List Nat) := [[w112,w5,w71,w1,w11,w38,w52],[w112,w5,w71,w1,w11,w38],[w275,w5,w3,w1,w11,w38],[w112,w5,w276,w1,w11,w38],[w5,w3,w1,w11,w277,w38],[w49,w4,w3,w1,w11,w38],[w4,w5,w3,w11,w35,w38],[w4,w266,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_19 : LevelN true s15_T 6 s15_d_6_19 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 153 [13493055391402067561,3765910373457216665,5766050092329283587,7145861600707026555,14355236701609494,3616584771278385843,765790069081921106,3107680211914895428,6583042244739146283,2501100562019388203,3103739566859117234,25714325873961819,161099274]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_20 : List (List Nat) := [[w278,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w40],[w5,w58,w1,w11,w50,w38],[w39,w5,w58,w1,w11,w38],[w5,w58,w1,w11,w38,w143],[w279,w5,w58,w1,w11,w38],[w5,w58,w3,w1,w48,w11,w38],[w5,w58,w3,w1,w11,w38,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_20 : LevelN true s15_T 6 s15_d_6_20 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 186 [3098479113716020960,195290858002858530,3690857348198935098,17750464976197272393,14965954156653717912,8897718898530716737,13448522210104010856,3712769501582082242,10305084408199883307,5332465314225158968,17764035015879103306,4191518830544792081,10607612285145548392,17438555205420628147,17536777198320234904,13444069734508]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_21 : List (List Nat) := [[w121,w5,w58,w3,w1,w11,w38],[w99,w5,w58,w3,w1,w11,w38],[w5,w58,w1,w11,w59,w38],[w41,w5,w58,w1,w11,w38],[w5,w58,w1,w11,w38,w40],[w122,w5,w58,w1,w11,w38],[w5,w58,w1,w48,w11,w38],[w5,w58,w1,w11,w38,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_21 : LevelN true s15_T 6 s15_d_6_21 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 183 [3670461433410429362,833160571794801456,18100868554580537792,18114589541724647347,9510383346873248299,4231891314531317862,17608981819896574971,3690487914977731413,12146453834534595130,12989141361585918175,1005076441175851938,3137658341290619817,4021490352673034027,9419437909271265067,12878789164789002934,4194158205770313650,13450839662951902607,43682]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_22 : List (List Nat) := [[w121,w5,w58,w1,w11,w38],[w99,w5,w58,w1,w11,w38],[w5,w125,w1,w24,w11,w38,w143],[w105,w5,w125,w1,w24,w11,w38],[w129,w5,w125,w3,w1,w11,w38],[w5,w3,w1,w43,w11,w38],[w129,w5,w3,w1,w11,w50,w38],[w5,w3,w1,w24,w48,w50,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_22 : LevelN true s15_T 6 s15_d_6_22 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 123 [13440544738230117450,4912213034871500450,3653184969820517163,6196868092990613123,6845756961857416075,2306407074347838473,14196761219193117699,8606590828472812657,10457481626563077477,2734441477013462809,12505970803696]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_23 : List (List Nat) := [[w129,w103,w5,w3,w1,w11,w38],[w60,w3,w1,w24,w11,w38],[w5,w3,w280,w24,w11,w38],[w5,w62,w3,w1,w11,w38],[w105,w39,w5,w1,w24,w11,w38],[w129,w39,w5,w3,w1,w11,w38],[w39,w5,w3,w1,w24,w48,w38],[w99,w39,w5,w3,w1,w24,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_23 : LevelN true s15_T 6 s15_d_6_23 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 121 [8897803136353211056,10660248676029169835,15418832722347142123,7072382047992833659,1057029052027789862,214190802144903236,14965708683853562027,17512809411565577712,10570513362487342873,17722377830584680498,301467337078355450,794310943391]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_24 : List (List Nat) := [[w281,w5,w3,w1,w11,w38],[w282,w5,w3,w1,w24,w11,w38],[w171,w3,w1,w24,w11,w38],[w283,w5,w3,w24,w11,w38],[w5,w3,w1,w126,w11,w38],[w5,w3,w1,w24,w115,w11,w38],[w5,w3,w1,w61,w11,w38],[w5,w3,w1,w24,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_24 : LevelN true s15_T 6 s15_d_6_24 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 181 [6225434848014251347,4803699416298954754,48032876815462834,7393127227722492682,13141510759640991398,5351689275549573296,11985867104912908352,144431036550349435,11542905423231844896,2496777990682158576,8621994856421654688,17846207799016569399,449799047363341]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_25 : List (List Nat) := [[w5,w3,w1,w24,w68,w11,w38],[w5,w3,w1,w24,w68,w38],[w105,w5,w3,w1,w284,w38],[w105,w285,w5,w3,w1,w38],[w5,w286,w3,w1,w11,w38],[w5,w116,w3,w1,w24,w11,w38],[w287,w5,w3,w1,w24,w11,w38],[w5,w3,w24,w11,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_25 : LevelN true s15_T 6 s15_d_6_25 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 175 [2306446301245625859,13887415715106825162,17397310951309037475,7386213745935585849,11646907976263866920,11172850821066527002,2164092323749994976,16337004138831153674,3602920823323231296,6696887979400143684,13146042745963687968,7378574512367116130,7359552628573910619,3125821836477209435,1905]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_26 : List (List Nat) := [[w127,w5,w3,w1,w11,w38],[w5,w288,w3,w1,w24,w11,w38],[w5,w289,w3,w1,w24,w11,w38],[w5,w150,w1,w24,w11,w38],[w5,w63,w3,w1,w24,w11,w38],[w5,w63,w1,w24,w11,w38],[w5,w3,w1,w131,w11,w38],[w142,w137,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_26 : LevelN true s15_T 6 s15_d_6_26 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 168 [7112966305455744338,12875866110035690149,1166502924032919026,8586970317292520496,12707454664564664107,8075283397681883906,247768559427195136,16628053738947620611,14136641085375720240,12876090431897776822,228334501823739666,13219848669054905091,6380037459077956130,36918935398]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_27 : List (List Nat) := [[w142,w5,w3,w290,w1,w11,w38],[w142,w5,w139,w3,w1,w11,w38],[w142,w5,w3,w138,w11,w38],[w142,w5,w3,w1,w11,w291,w38],[w142,w5,w3,w1,w292,w11,w38],[w142,w5,w125,w3,w1,w11,w38],[w142,w5,w3,w1,w11,w50,w38],[w142,w103,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_27 : LevelN true s15_T 6 s15_d_6_27 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 41 [17772323873201783558,171701961098627177,6967258770437058592,768]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_28 : List (List Nat) := [[w142,w39,w5,w3,w1,w11,w38],[w9,w5,w3,w1,w11,w38,w293],[w294,w9,w5,w3,w1,w11,w38],[w9,w5,w125,w1,w11,w38,w143],[w105,w9,w5,w125,w1,w11,w38],[w9,w5,w125,w3,w11,w38,w52],[w295,w5,w3,w1,w11,w38],[w9,w296,w5,w3,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_28 : LevelN true s15_T 6 s15_d_6_28 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 61 [1153245826716695026,11630665377440475178,10805047724646363,16174185481672681746,444063947617]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_29 : List (List Nat) := [[w9,w5,w3,w11,w50,w38,w52],[w9,w5,w3,w1,w48,w50,w38],[w254,w9,w5,w3,w1,w11,w38],[w9,w5,w3,w1,w11,w38,w255],[w103,w9,w5,w3,w11,w38,w52],[w128,w5,w3,w1,w11,w38],[w9,w60,w3,w1,w11,w38],[w9,w5,w3,w1,w11,w38,w297]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_29 : LevelN true s15_T 6 s15_d_6_29 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 78 [8013859131808510299,12287656077244663908,2306518315569996251,370743824998602385,11093816115269257904,13605188651448186235,260405989783]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_30 : List (List Nat) := [[w105,w9,w39,w5,w1,w11,w38],[w9,w39,w5,w3,w11,w38,w52],[w9,w39,w5,w3,w1,w48,w38],[w99,w9,w39,w5,w3,w1,w38],[w298,w5,w3,w1,w11,w38],[w9,w5,w3,w299,w11,w38],[w9,w282,w5,w3,w1,w11,w38],[w300,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_30 : LevelN true s15_T 6 s15_d_6_30 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 86 [12452313724295245847,4556732370161192923,14318060797961858829,6955811824141008953,5048928481904374651,6927213686544879460,1382921755255899003,42662]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_31 : List (List Nat) := [[w9,w171,w3,w1,w11,w38],[w9,w5,w3,w11,w143,w52],[w9,w5,w3,w1,w115,w11,w38],[w105,w148,w5,w3,w1,w11,w38],[w148,w5,w3,w1,w11,w38],[w105,w9,w5,w3,w1,w82,w38],[w9,w5,w3,w1,w82,w38],[w105,w9,w5,w3,w1,w68,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_31 : LevelN true s15_T 6 s15_d_6_31 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 107 [6453852581617009925,9846475965562791338,9942444569208175386,2306499931620096847,7363388880130663416,17510544720751828994,8072555203720068323,11810592174567790993,34157591863]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_32 : List (List Nat) := [[w9,w5,w3,w1,w68,w11,w38],[w9,w5,w3,w1,w68,w38],[w301,w5,w3,w1,w11,w38],[w9,w5,w3,w302,w11,w38],[w9,w5,w116,w3,w1,w11,w38],[w9,w279,w5,w3,w11,w52],[w9,w137,w3,w11,w38,w52],[w9,w5,w71,w3,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_32 : LevelN true s15_T 6 s15_d_6_32 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 106 [3459675167683389058,11799880803808694954,172878427213964234,4899924874559521568,144156240520483296,12142009940583168130,9952538809084000122,12517189502246632072]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_33 : List (List Nat) := [[w9,w262,w5,w3,w11,w38,w52],[w9,w5,w3,w11,w52,w88],[w99,w9,w5,w3,w11,w52],[w9,w5,w3,w200,w11,w38,w52],[w303,w9,w5,w3,w11,w38,w52],[w144,w5,w3,w1,w11,w38],[w287,w9,w5,w3,w1,w11,w38],[w9,w5,w3,w11,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_33 : LevelN true s15_T 6 s15_d_6_33 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 124 [1250693890883050253,8841964134782867585,11508095113498809719,1250693842761100922,8492687636265667467,7133765334223647002,17541286767230058534,6586342683050882755,1307282226141670854,8634513669860234971,85]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_34 : List (List Nat) := [[w9,w5,w288,w3,w1,w11,w38],[w9,w5,w289,w3,w1,w11,w38],[w146,w5,w3,w1,w11,w38],[w9,w5,w150,w1,w11,w38],[w9,w5,w63,w3,w1,w11,w38],[w9,w5,w63,w1,w11,w38],[w9,w5,w3,w147,w11,w38],[w178,w304,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_34 : LevelN true s15_T 6 s15_d_6_34 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 113 [3459738888195747843,7419511235284042342,1225004576038513527,13220083054534581211,17811740031001799165,102504376738540662,7812667196936401168,16160048812211795703,3099981154263261457,1033]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_35 : List (List Nat) := [[w304,w5,w3,w1,w11,w38,w52],[w27,w5,w3,w72,w11,w38],[w5,w151,w3,w1,w72,w11,w38],[w5,w3,w1,w72,w50,w38],[w39,w5,w3,w1,w72,w38],[w105,w5,w3,w1,w72,w11,w38],[w5,w3,w72,w11,w38,w52],[w5,w3,w1,w11,w38,w305]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_35 : LevelN true s15_T 6 s15_d_6_35 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 163 [2920221532585603473,13114594862733337088,15921181429712052400,14929633975838224840,8907971045258998589,9809445965903923320,3678045618186191394,15050808087430636049,17756312763699835508,9589954771002388921,7066729534860648725,1301825079784532609,102105602]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_36 : List (List Nat) := [[w306,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w11,w154],[w27,w5,w3,w1,w11,w38,w154],[w105,w5,w3,w1,w11,w154],[w5,w3,w1,w11,w154,w52],[w5,w3,w1,w307,w11,w38],[w308,w3,w1,w11,w38],[w18,w5,w153,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_36 : LevelN true s15_T 6 s15_d_6_36 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 151 [2689302247166420313,2985225716680272406,10633302465984078361,2459408072902289683,4299266391055933952,5859492683800746401,7193697016363426529,1288595756423669019,9761585199439828257,2440984128877629922,3145465410768462110,32]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_37 : List (List Nat) := [[w18,w5,w3,w1,w179,w38],[w178,w18,w5,w3,w1,w50,w38],[w18,w5,w3,w1,w309,w38],[w18,w5,w3,w1,w11,w38,w310],[w311,w18,w5,w3,w1,w11,w38],[w27,w18,w5,w3,w1,w38,w88],[w18,w5,w3,w1,w50,w38,w52],[w254,w18,w5,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_37 : LevelN true s15_T 6 s15_d_6_37 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 82 [288371122784702944,792834065905167106,2965841055844548635,14276449976215281803,17073739622859705236,4688723991747562911,2994937033949732]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_38 : List (List Nat) := [[w105,w97,w5,w3,w1,w11,w38],[w97,w5,w3,w1,w11,w38],[w18,w81,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w113,w11,w38],[w105,w18,w5,w3,w1,w82,w38],[w18,w5,w3,w1,w82,w38],[w156,w5,w3,w1,w11,w38,w52],[w156,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_38 : LevelN true s15_T 6 s15_d_6_38 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 131 [1172062971257500146,14058726737711667,12761525284285456912,18203585020208029200,13184495304456692256,1277055410462732324,17429213619643351296,1247779122084839648,2671007314282285605,1291677491854123520,1]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_39 : List (List Nat) := [[w18,w5,w71,w3,w1,w11,w38],[w18,w5,w3,w1,w52,w88],[w303,w18,w5,w3,w1,w38,w52],[w303,w18,w5,w3,w1,w38],[w5,w3,w1,w68,w32,w38],[w5,w3,w1,w11,w312,w38],[w178,w5,w21,w3,w1,w11,w38],[w5,w21,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_39 : LevelN true s15_T 6 s15_d_6_39 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 112 [6705283405548752370,2134567752970592123,3321150356043403611,1159279052947857688,11678139695591718916,1157468878603935778,11701870386352369824,9611811009446412802,207685354265]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_40 : List (List Nat) := [[w39,w5,w3,w1,w160,w38],[w105,w5,w3,w1,w160,w11,w38],[w5,w3,w1,w11,w38,w313],[w178,w5,w3,w1,w11,w253],[w27,w5,w3,w1,w11,w38,w253],[w5,w3,w1,w11,w253,w52],[w12,w5,w153,w3,w1,w11,w38],[w12,w5,w3,w1,w314,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_40 : LevelN true s15_T 6 s15_d_6_40 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 137 [8080209215488033504,17326301116103061504,13349305255837249037,13359465814129915445,4395532379083638309,1807149959570063513,412530250404180883,42926142332974512,12835825189452272905,164418778402300080]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_41 : List (List Nat) := [[w178,w12,w39,w5,w3,w1,w38],[w12,w5,w3,w1,w315,w38],[w12,w5,w3,w1,w11,w38,w310],[w311,w12,w5,w3,w1,w11,w38],[w121,w12,w27,w5,w3,w1,w38],[w12,w5,w3,w1,w38,w297],[w105,w12,w39,w5,w1,w38],[w12,w39,w5,w3,w1,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_41 : LevelN true s15_T 6 s15_d_6_41 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 86 [144220750387227394,628594860909265473,2306755663727987465,1152939097365525435,16078555568838820257,1156421335482303712,413608969376825691]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_42 : List (List Nat) := [[w105,w98,w5,w3,w1,w11,w38],[w98,w5,w3,w1,w11,w38],[w12,w81,w5,w3,w1,w11,w38],[w12,w5,w3,w1,w113,w11,w38],[w105,w12,w5,w3,w1,w68,w38],[w12,w5,w3,w1,w68,w38],[w5,w3,w1,w11,w162,w38,w52],[w5,w3,w1,w11,w162,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_42 : LevelN true s15_T 6 s15_d_6_42 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 122 [4777771592820535040,5976276866151079972,9015654501892349986,250829632662800896,14969851497996038,13848021241004425995,1299325885572252163,18011938089625211253,6580070308082549507,382906743118635041]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_43 : List (List Nat) := [[w12,w5,w71,w3,w1,w11,w38],[w12,w5,w3,w1,w200,w38,w52],[w12,w5,w3,w1,w200,w38],[w316,w5,w3,w1,w11,w38],[w33,w5,w3,w1,w82,w38],[w5,w3,w1,w317,w11,w38],[w5,w3,w1,w318,w38],[w5,w319,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_43 : LevelN true s15_T 6 s15_d_6_43 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 149 [1117468521784020464,8531800259876514148,2486305861841076498,2694932764374020099,16258463184235593738,2166256808635747841,3833460897435617802,216454334402683701,1143943584647603998,9015698351278094096,2167889063961536474]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_44 : List (List Nat) := [[w5,w320,w3,w1,w321,w11,w38],[w322,w5,w3,w1,w321,w11,w38],[w323,w5,w3,w1,w11,w38],[w5,w324,w1,w11,w50,w38],[w5,w3,w1,w11,w325,w38],[w5,w3,w1,w11,w255,w167],[w60,w3,w1,w11,w38,w167],[w5,w3,w1,w11,w297,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_44 : LevelN true s15_T 6 s15_d_6_44 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 137 [3842590869206294912,47921132501881653,14899265615117478940,290931943077525633,2316633969627607476,10600938720660068608,648533949413439891,12321934457834508688,1806402681668549297,1302089008626073617,153227922]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_45 : List (List Nat) := [[w5,w3,w326,w1,w11,w38],[w171,w3,w1,w11,w38,w167],[w5,w324,w1,w11,w38,w143],[w81,w3,w1,w11,w38,w167],[w5,w3,w1,w82,w38,w167],[w5,w3,w1,w68,w38,w167],[w5,w324,w3,w1,w11,w38,w88],[w121,w5,w324,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_45 : LevelN true s15_T 6 s15_d_6_45 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 133 [2694931453904699970,43422027860746752,5422793924587993,11116066871521687955,3538440731748899123,142311007884161081,3571655294378348571,2387215500737351728,2315854063460415761,603344]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_46 : List (List Nat) := [[w178,w81,w3,w1,w11,w38],[w178,w5,w3,w1,w251,w11,w38],[w178,w5,w3,w1,w168,w38],[w178,w5,w3,w1,w169,w38],[w96,w5,w327,w1,w11,w38],[w96,w5,w3,w1,w138,w11,w38],[w96,w5,w3,w1,w11,w179,w38],[w96,w5,w3,w1,w314,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_46 : LevelN true s15_T 6 s15_d_6_46 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 79 [10712174086956791092,16203831613494462614,3538037004828710811,1236196101757417739,16203717927161631122,1007646192100187805,76316758672154062]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_47 : List (List Nat) := [[w142,w5,w3,w327,w1,w11,w38],[w178,w328,w5,w3,w1,w11,w38],[w178,w171,w3,w1,w11,w38],[w178,w5,w3,w1,w228,w11,w38],[w178,w5,w3,w228,w11,w38],[w329,w5,w153,w1,w11,w38],[w329,w5,w3,w1,w138,w11,w38],[w142,w5,w153,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_47 : LevelN true s15_T 6 s15_d_6_47 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 65 [10665935876893358125,10707602344801859840,43511216709462346,11666868406853200220,16077461308901661337,8464353488608]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_48 : List (List Nat) := [[w330,w5,w153,w3,w1,w11,w38],[w331,w5,w153,w3,w1,w11,w38],[w178,w5,w3,w1,w332,w11,w38],[w5,w3,w1,w332,w11,w38],[w5,w153,w1,w11,w38,w143],[w5,w153,w3,w1,w11,w90,w38],[w240,w5,w153,w3,w1,w11,w38],[w5,w153,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_48 : LevelN true s15_T 6 s15_d_6_48 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 66 [372497704307107568,3833460899319497400,4152653692119556917,2318225769080893441,242123945431396355,2068328834]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_49 : List (List Nat) := [[w5,w153,w3,w1,w11,w38,w88],[w121,w5,w153,w3,w1,w11,w38],[w330,w5,w3,w1,w138,w11,w38],[w331,w5,w3,w1,w138,w11,w38],[w178,w27,w5,w3,w138,w11,w38],[w178,w5,w333,w3,w1,w11,w38],[w27,w5,w3,w138,w11,w38],[w5,w333,w3,w1,w138,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_49 : LevelN true s15_T 6 s15_d_6_49 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 56 [8079494016236798175,13044739566592671085,6919367872281123634,17356598661511415440,59820794121713]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_50 : List (List Nat) := [[w334,w5,w3,w1,w138,w11,w38],[w5,w125,w3,w1,w138,w11,w38],[w5,w3,w1,w138,w11,w50,w38],[w103,w5,w3,w1,w138,w11,w38],[w39,w5,w3,w1,w138,w11,w38],[w5,w3,w1,w138,w11,w38,w143],[w105,w5,w3,w1,w138,w11,w38],[w5,w3,w138,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_50 : LevelN true s15_T 6 s15_d_6_50 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 86 [7494556037062615942,2355488570614013728,17356633443843235712,13936557195101601845,8002324467578077186,7396026216653254879,6365372272912036537,2284557669]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_51 : List (List Nat) := [[w5,w3,w335,w1,w138,w11,w38],[w336,w5,w3,w1,w138,w11,w38],[w5,w3,w1,w138,w11,w38,w88],[w121,w5,w3,w1,w138,w11,w38],[w178,w137,w3,w1,w11,w38],[w178,w5,w139,w3,w1,w11,w38],[w142,w5,w3,w1,w11,w179,w38],[w142,w5,w3,w1,w314,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_51 : LevelN true s15_T 6 s15_d_6_51 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 44 [2377919939230467792,9901796452111763240,3272420603853048136,2012]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_52 : List (List Nat) := [[w178,w5,w337,w3,w1,w11,w38],[w178,w5,w3,w1,w307,w11,w38],[w330,w5,w3,w1,w179,w38],[w178,w39,w5,w3,w1,w179,w38],[w178,w5,w338,w3,w1,w11,w38],[w178,w339,w5,w3,w1,w11,w38],[w178,w5,w340,w3,w1,w11,w38],[w178,w5,w3,w1,w341,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_52 : LevelN true s15_T 6 s15_d_6_52 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 50 [45406022362413312,228261431711822513,3674980599162548256,86513296]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_53 : List (List Nat) := [[w331,w5,w3,w1,w314,w38],[w178,w342,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w314,w50,w38],[w178,w5,w3,w1,w11,w343,w38],[w5,w3,w1,w11,w343,w38],[w188,w5,w3,w1,w11,w38],[w5,w3,w1,w344,w11,w38],[w178,w180,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_53 : LevelN true s15_T 6 s15_d_6_53 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 108 [194526812420246289,3134596284854383280,225373910351963292,10381084273092452867,1842535357322843450,2545471901418242064,7349892184327586304,9805654956387601163]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_54 : List (List Nat) := [[w178,w19,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w345,w11,w38],[w346,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w347,w38],[w178,w198,w5,w3,w1,w11,w38],[w178,w240,w5,w3,w1,w50,w38],[w178,w296,w5,w3,w1,w11,w38],[w178,w22,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_54 : LevelN true s15_T 6 s15_d_6_54 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 78 [10690123503398093344,2954371411790209594,3653175830816928233,10395433977960092210,7599304409746616576,420481398]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_55 : List (List Nat) := [[w178,w5,w3,w1,w348,w11,w38],[w349,w5,w3,w1,w11,w38],[w166,w5,w3,w1,w11,w38],[w178,w60,w5,w3,w1,w11,w38],[w178,w60,w3,w1,w11,w38],[w178,w5,w3,w1,w280,w11,w38],[w178,w39,w5,w3,w1,w90,w38],[w178,w283,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_55 : LevelN true s15_T 6 s15_d_6_55 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 91 [6225434849656796777,3319912349212745730,10529698032283627523,2457471787326378385,3094578727411974162,7599329688381664033,14306110719340249782,8]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_56 : List (List Nat) := [[w178,w5,w3,w1,w113,w11,w38],[w178,w5,w3,w1,w82,w38],[w178,w5,w3,w1,w68,w38],[w350,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w185,w38],[w178,w51,w3,w1,w11,w38],[w178,w5,w351,w3,w1,w11,w38],[w178,w5,w352,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_56 : LevelN true s15_T 6 s15_d_6_56 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 126 [8002326097512464521,12801792731373373817,14519339087569293585,16485085504213283,12686668266587103827,3110620808524036849,12749972024428876370,134853451987280095,3580846100625166769,1370100009608950528]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_57 : List (List Nat) := [[w178,w5,w71,w3,w1,w11,w38],[w187,w180,w5,w3,w1,w11,w38],[w180,w5,w3,w1,w11,w38,w181],[w5,w3,w1,w11,w38,w181],[w188,w180,w5,w3,w1,w11,w38],[w182,w180,w5,w3,w1,w11,w38],[w353,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w190]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_57 : LevelN true s15_T 6 s15_d_6_57 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 109 [6672218135010181813,4247336460322210271,10394388536110389768,11025377659808212253,16104881694961539249,5400662435716695041,297240145494541209,8904799785481571648,134991811427500803,160440357]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_58 : List (List Nat) := [[w192,w5,w3,w1,w48,w11,w38],[w192,w5,w3,w1,w11,w38,w88],[w121,w192,w5,w3,w1,w11,w38],[w99,w192,w5,w3,w1,w11,w38],[w354,w5,w3,w1,w11,w38],[w355,w5,w3,w1,w11,w38],[w356,w5,w3,w1,w11,w38],[w357,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_58 : LevelN true s15_T 6 s15_d_6_58 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 108 [10984312418445827570,134828378315358225,5773038009296911112,16221443591157854753,618104574636849,8185593589559349282,1842288916982750727,225743047739074048,9603211368752432]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_59 : List (List Nat) := [[w358,w5,w3,w1,w11,w38],[w359,w5,w3,w1,w11,w38],[w5,w3,w1,w360,w38],[w5,w3,w1,w361,w38],[w49,w27,w5,w3,w1,w11,w38],[w27,w5,w3,w11,w35,w38],[w27,w266,w5,w3,w1,w11,w38],[w27,w267,w5,w3,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_59 : LevelN true s15_T 6 s15_d_6_59 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 141 [3756004659315082137,168433292959521091,8205727185295217696,10844070496817776486,1288775390766243334,16221440167181935390,3126091017383779873,7357574894691818998,798978893874070050,16146428701823731211,6597179867234]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_60 : List (List Nat) := [[w27,w269,w5,w3,w1,w11,w38],[w27,w102,w5,w3,w1,w11,w38],[w5,w3,w1,w362,w11,w38],[w5,w3,w1,w11,w38,w363],[w105,w19,w5,w1,w11,w38],[w19,w5,w3,w1,w11,w38,w52],[w183,w5,w3,w1,w11,w38],[w5,w3,w345,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_60 : LevelN true s15_T 6 s15_d_6_60 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 131 [10012266901749740451,16168013176710845968,2605633195657265768,144678573517127172,72060892625109760,412644373247923792,11029972055361606912,17919855834031949953,5994672727737675805,14637280508470452501,203]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_61 : List (List Nat) := [[w364,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w293,w52],[w365,w5,w3,w1,w11,w38],[w5,w3,w1,w366,w11,w38],[w5,w3,w1,w68,w38],[w367,w5,w1,w11,w38],[w5,w125,w1,w11,w143,w52],[w137,w5,w125,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_61 : LevelN true s15_T 6 s15_d_6_61 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 156 [2689302246450046025,5842067271516296704,225833456920355153,2536652773086618928,3833465315146985746,238696438099418661,224636696523324464,2441265596607881731,16293585709265444894,6562274750832451089,12760300124397674380,14641237582401115573]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_62 : List (List Nat) := [[w368,w5,w3,w1,w11,w38,w52],[w198,w5,w3,w1,w369,w11,w38],[w5,w3,w1,w369,w11,w38],[w295,w198,w5,w3,w1,w11,w38],[w198,w5,w3,w1,w11,w38,w370],[w5,w3,w1,w11,w38,w370],[w346,w198,w5,w3,w1,w11,w38],[w198,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_62 : LevelN true s15_T 6 s15_d_6_62 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 108 [128079182326550805,7450366681989672971,1298727887159166052,1946031753406140822,329247933387020698,144838350347548932,12317786679774654873,14916448749998956390,2952863217]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_63 : List (List Nat) := [[w51,w5,w3,w1,w50,w38],[w5,w351,w1,w50,w38],[w371,w5,w3,w1,w11,w38],[w137,w5,w3,w1,w11,w50,w38],[w5,w71,w1,w11,w50,w38,w52],[w5,w71,w1,w11,w50,w38],[w5,w3,w1,w200,w50,w38,w52],[w5,w3,w1,w11,w101,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_63 : LevelN true s15_T 6 s15_d_6_63 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 136 [13911621929058397952,122072210906754817,2193780992176554112,2162264168095396320,443150886477472838,7591773443844351488,16103184151789712825,2386331723793207041,4683074031147455503,3727628307910365663,11043094082680683387,13144043248189313503,86449]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_64 : List (List Nat) := [[w5,w3,w1,w11,w101,w38],[w49,w5,w3,w1,w50,w38],[w5,w3,w1,w50,w35,w38],[w5,w3,w50,w35,w38],[w102,w5,w3,w1,w50,w38],[w5,w3,w1,w82,w38],[w5,w3,w1,w372,w11,w38],[w5,w3,w1,w11,w38,w373]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_64 : LevelN true s15_T 6 s15_d_6_64 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 227 [12319572573422337311,8481881401916988916,144708311539211099,3684513721523133275,13699668638917131183,1128752113523618288,8004294321928892607,8150938229492374387,8192367086118832947,818348650117728113,12671718330300324622,12835841342847393278,13092258077403194608,1204063479982131984,8070680458758812081,307244829843463,1842286716092547850,5793632437847199712,2766911598343775056,3748131379491243522,11025377472267653168]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_65 : List (List Nat) := [[w22,w5,w3,w1,w11,w38,w52],[w5,w3,w1,w11,w255,w52],[w374,w5,w3,w1,w11,w38],[w103,w60,w5,w1,w11,w38],[w5,w3,w1,w11,w375,w38,w52],[w103,w137,w5,w3,w1,w11,w38],[w103,w5,w71,w1,w11,w38,w52],[w103,w262,w5,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_65 : LevelN true s15_T 6 s15_d_6_65 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 91 [8836130715384285977,6598779591812880522,6124901785645978971,11043389396896440400,12817808738758499844,3508480053343301567,53227586919104]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_66 : List (List Nat) := [[w60,w5,w3,w1,w145,w11,w38],[w5,w3,w1,w145,w11,w38],[w128,w60,w5,w3,w1,w11,w38],[w60,w5,w3,w1,w11,w38,w184],[w5,w3,w1,w11,w38,w184],[w166,w60,w5,w3,w1,w11,w38],[w105,w60,w5,w1,w11,w38],[w60,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_66 : LevelN true s15_T 6 s15_d_6_66 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 108 [12691331907240023675,2442644264804569703,17849589763469869152,4774538127680311692,10448916719964062724,17415906708996825105,1156282689918071069,2167761476844204512,14934532258353060197,3002836105916]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_67 : List (List Nat) := [[w5,w3,w280,w11,w38,w52],[w5,w3,w1,w11,w38,w376],[w5,w3,w1,w11,w297,w52],[w105,w39,w5,w207,w1,w11,w38],[w105,w39,w81,w5,w1,w11,w38],[w105,w39,w5,w1,w113,w11,w38],[w105,w39,w5,w1,w82,w38],[w39,w5,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_67 : LevelN true s15_T 6 s15_d_6_67 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 137 [6124919384887178875,1594592100535637521,2382457192380146070,12184666545001078817,10525561131572985881,1949796813552035154,74293657979928321,5706482047812874879,70634689478688563,13780453249561837328,2162256815111769600,1966561]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_68 : List (List Nat) := [[w105,w39,w5,w1,w90,w38],[w39,w51,w5,w3,w1,w38],[w39,w5,w3,w90,w38,w52],[w39,w377,w5,w3,w1,w38],[w5,w3,w163,w1,w11,w38,w52],[w5,w3,w163,w1,w11,w38],[w39,w137,w5,w3,w1,w11,w38],[w99,w39,w5,w3,w1,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_68 : LevelN true s15_T 6 s15_d_6_68 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 136 [73323260833366043,874225122768978193,9155377201279930658,1282142371753106932,6564759230767645937,8147611103012984241,8579638984739811874,4737581140550204177,1459412393532531167,2671005188991550211,2013850206047904256,1250619225783337520,1160183]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_69 : List (List Nat) := [[w303,w39,w5,w3,w1,w38,w52],[w49,w39,w5,w3,w1,w38],[w39,w5,w3,w1,w35,w38],[w39,w5,w3,w35,w38],[w39,w102,w5,w3,w1,w38],[w39,w5,w63,w1,w38],[w39,w5,w3,w1,w147,w38],[w5,w3,w1,w378,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_69 : LevelN true s15_T 6 s15_d_6_69 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 137 [16083231841492492817,12830951197490016305,2267832765307031728,12735123540589663218,8464182566826165,818347862216717282,7491033412723159519,16176390760268083681,1689455070412988435,8606171041586086145,9725310098126799329,3108065384805197559,172832245759161654,1327392]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_70 : List (List Nat) := [[w298,w379,w5,w3,w1,w11,w38],[w380,w5,w3,w1,w299,w11,w38],[w380,w5,w3,w1,w11,w38],[w5,w3,w1,w381,w11,w38],[w300,w171,w5,w3,w1,w11,w38],[w5,w71,w1,w11,w38,w143],[w283,w5,w3,w11,w38,w52],[w5,w71,w1,w11,w143,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_70 : LevelN true s15_T 6 s15_d_6_70 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 133 [3342087928245086661,5967586175600637267,362163504131710037,7214769241772279365,1412627953537758537,3751382386862129968,10759105378414606947,6968679820500376170,13356437006319741545,14426664548799925]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_71 : List (List Nat) := [[w5,w207,w3,w1,w11,w82,w38],[w5,w207,w3,w1,w82,w38],[w5,w207,w3,w1,w68,w11,w38],[w5,w207,w3,w1,w68,w38],[w81,w5,w3,w1,w113,w11,w38],[w81,w5,w3,w1,w11,w82,w38],[w81,w5,w3,w1,w82,w38],[w81,w5,w3,w1,w68,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_71 : LevelN true s15_T 6 s15_d_6_71 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 147 [9160322810319684943,230696938787974705,1153800495964827658,9962623721476097,11063086137180553250,17305782660429906739,14286909381819765330,17514501218604053748,8286799434651482756,3688729681463862266,190053830139166522,652736463392]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_72 : List (List Nat) := [[w81,w5,w3,w1,w68,w38],[w5,w3,w1,w382,w11,w38],[w148,w81,w5,w3,w1,w11,w38],[w383,w81,w5,w3,w1,w11,w38],[w384,w81,w5,w3,w1,w11,w38],[w81,w5,w3,w1,w11,w90,w38],[w240,w81,w5,w3,w1,w11,w38],[w5,w3,w1,w113,w11,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_72 : LevelN true s15_T 6 s15_d_6_72 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 97 [732666145478279987,3938845098933029138,11729174455539610933,5716359037258310246,14568023421423127143,13787383475249029807,14062480109048406023,158931616100]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_73 : List (List Nat) := [[w5,w3,w1,w113,w82,w38],[w5,w3,w1,w113,w68,w11,w38],[w5,w3,w1,w113,w68,w38],[w105,w158,w5,w3,w1,w11,w38],[w158,w5,w3,w1,w113,w11,w38],[w158,w5,w3,w1,w11,w38],[w5,w3,w113,w11,w38,w52],[w5,w3,w385,w1,w113,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_73 : LevelN true s15_T 6 s15_d_6_73 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 132 [3723983908004373491,9198586721857635075,5503680292651006363,4586425697093951493,4362846621348869039,6074284492266930841,10827180325389946668,3842448325282488129,11066503122997367605,10856668846361040172,3847593290683878298,7260997796792718165,2]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_74 : List (List Nat) := [[w386,w5,w3,w1,w113,w11,w38],[w5,w3,w1,w113,w11,w38,w88],[w121,w5,w3,w1,w113,w11,w38],[w5,w3,w1,w68,w82,w38],[w105,w57,w5,w3,w1,w11,w38],[w105,w5,w3,w387,w1,w82,w38],[w105,w240,w5,w3,w1,w82,w38],[w105,w209,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_74 : LevelN true s15_T 6 s15_d_6_74 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 88 [1168444551502861826,5621347758896175098,13941384196945616931,1378385357605433347,10377392986600591140,8294383752389536753,17342219180339040787,55]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_75 : List (List Nat) := [[w105,w28,w5,w3,w1,w82,w38],[w105,w57,w5,w3,w1,w82,w38],[w105,w5,w3,w215,w1,w82,w38],[w105,w209,w5,w3,w1,w82,w38],[w57,w5,w3,w1,w11,w38],[w57,w5,w3,w1,w82,w38],[w388,w5,w3,w1,w82,w38],[w5,w63,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_75 : LevelN true s15_T 6 s15_d_6_75 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 145 [2247781358328094195,13331754364609229107,4357935312370084849,9199719033232372153,11664364156250882051,122083174203431202,16154680272796385392,8578599836436799090,720701147720687616,727772287443601998,8205611300479306359,8200493187418152990,122903]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_76 : List (List Nat) := [[w5,w3,w1,w82,w38,w52],[w105,w212,w5,w3,w1,w11,w38],[w105,w5,w3,w1,w11,w133,w38],[w105,w5,w3,w1,w68,w90,w38],[w105,w212,w5,w3,w1,w68,w38],[w105,w5,w3,w1,w68,w133,w38],[w212,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w133,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_76 : LevelN true s15_T 6 s15_d_6_76 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 151 [3871151371913373610,1265922393479589945,5693679784719506321,17565748494247892982,13835905791903683227,13801263694315827971,11237546218203371510,5980835421172777731,2495558312522294630,368718776805171723,7070704406468715620,76672403826086434]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_77 : List (List Nat) := [[w5,w3,w1,w68,w90,w38],[w5,w3,w1,w68,w389,w38],[w212,w5,w3,w1,w68,w38],[w5,w3,w1,w68,w133,w38],[w5,w3,w1,w68,w38,w52],[w105,w5,w3,w1,w11,w104,w38],[w5,w3,w1,w11,w104,w38],[w105,w51,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_77 : LevelN true s15_T 6 s15_d_6_77 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 164 [2689176883244913119,3612628109696704786,2310656842291986480,14514860934612320306,15141297841232741027,8044363378650313239,13988233434107743145,11141924254672560675,1809901899426208161,3728703142088544814,4922961366933147440,13996091588309402592,17533953654523241763,1802307494212210555,4714799]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_78 : List (List Nat) := [[w105,w390,w5,w3,w1,w11,w38],[w105,w377,w5,w3,w1,w11,w38],[w5,w3,w1,w391,w11,w38],[w301,w392,w5,w3,w1,w11,w38],[w279,w137,w5,w3,w1,w11,w52],[w199,w51,w5,w3,w1,w11,w38],[w107,w51,w5,w3,w1,w11,w38],[w51,w5,w3,w1,w11,w38,w186]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_78 : LevelN true s15_T 6 s15_d_6_78 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 77 [2842726969107289874,6973349379174720177,2307534203690157156,1709142633289684033,16210411135994727307,1809253109395817345,807193870815]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_79 : List (List Nat) := [[w5,w3,w1,w11,w38,w186],[w350,w51,w5,w3,w1,w11,w38],[w51,w5,w3,w11,w38,w52],[w137,w5,w3,w11,w90,w38,w52],[w5,w71,w3,w11,w90,w38,w52],[w5,w3,w200,w90,w38,w52],[w393,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w394]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_79 : LevelN true s15_T 6 s15_d_6_79 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 142 [1986140457498853530,1952750381244814613,13912107153295303097,12806085988638192313,16554425047404937654,7399785395486706673,13834313930476968860,1231190631036083308,166938017323427350,10491417245027767328,7306273471206081090,2432827921]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_80 : List (List Nat) := [[w395,w5,w3,w1,w11,w38],[w5,w396,w1,w11,w38],[w137,w5,w71,w3,w1,w11,w38],[w262,w137,w5,w3,w1,w11,w38],[w99,w137,w5,w3,w1,w11,w52],[w137,w5,w3,w1,w200,w11,w38],[w303,w137,w5,w3,w1,w11,w38],[w261,w137,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_80 : LevelN true s15_T 6 s15_d_6_80 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 100 [1243523832823677730,11989724730313811556,2441828553858093538,8879480547204784414,13407074816457479416,10022421573262213335,9926091389364372107,17320118561602543632,12141054100]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_81 : List (List Nat) := [[w397,w137,w5,w3,w1,w11,w38],[w398,w137,w5,w3,w1,w11,w38],[w399,w137,w5,w3,w1,w11,w38],[w5,w139,w3,w1,w11,w38,w52],[w142,w5,w71,w3,w1,w11,w38],[w142,w262,w5,w3,w1,w11,w38],[w142,w5,w3,w1,w200,w11,w38],[w142,w303,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_81 : LevelN true s15_T 6 s15_d_6_81 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 50 [13875317472561264627,2161093599467788425,3568997823994257381,3278813368684023880,2046659026182]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_82 : List (List Nat) := [[w201,w5,w3,w1,w11,w38,w52],[w5,w71,w1,w11,w38,w400],[w5,w71,w3,w1,w11,w52,w88],[w99,w5,w71,w3,w1,w11,w52],[w5,w71,w3,w1,w200,w11,w38],[w5,w71,w3,w1,w11,w38,w401],[w402,w5,w71,w3,w1,w11,w38],[w303,w5,w71,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_82 : LevelN true s15_T 6 s15_d_6_82 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 65 [12293188250762756120,7381047259986615190,13524797295368246287,17562757005933022997,1005253491599155485,1169724245752393812,266075]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_83 : List (List Nat) := [[w201,w5,w3,w1,w11,w38],[w5,w71,w3,w1,w11,w38,w88],[w121,w5,w71,w3,w1,w11,w38],[w5,w3,w1,w360,w38,w52],[w5,w3,w1,w361,w38,w52],[w311,w262,w5,w1,w11,w38],[w311,w5,w3,w1,w200,w11,w38],[w311,w303,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_83 : LevelN true s15_T 6 s15_d_6_83 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 119 [9232381806197605171,10470932055717786376,10645104366128592819,3474023234040146279,530177800697241696,7140921658795780358,6994673160408666291,7349881629825563574,68913866505]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_84 : List (List Nat) := [[w221,w5,w3,w1,w11,w38,w52],[w5,w3,w1,w200,w52,w88],[w5,w150,w1,w11,w52],[w222,w5,w3,w1,w11,w38,w52],[w403,w5,w3,w1,w11,w38,w52],[w5,w3,w1,w200,w38,w401],[w222,w5,w3,w1,w11,w38],[w5,w404,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_84 : LevelN true s15_T 6 s15_d_6_84 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 128 [1006537850916193048,2454908068087601786,1705159911519509435,17922391054849497947,6582879176311404433,16221503056736795569,10338083418152834482,1804596755016297920,7000315614502893162,1225509434314195746,223246080842707120,198914]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_85 : List (List Nat) := [[w5,w405,w1,w11,w38,w52],[w5,w396,w3,w1,w11,w38,w52],[w5,w396,w1,w11,w38,w52],[w402,w303,w5,w3,w1,w38],[w223,w5,w3,w1,w11,w38,w52],[w5,w406,w3,w1,w11,w38,w52],[w223,w5,w3,w1,w11,w38],[w407,w89,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_85 : LevelN true s15_T 6 s15_d_6_85 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 131 [1180148821211617642,6991277679457474078,10853872340165485337,7052930818827249313,2746623021914596065,2415443522556527009,2420216913989693828,10527088863195184,2016497925964859426,41660649937]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_86 : List (List Nat) := [[w408,w89,w5,w3,w1,w11,w38],[w409,w5,w3,w1,w11,w38],[w5,w3,w1,w410,w38],[w411,w5,w3,w1,w38],[w412,w49,w5,w3,w1,w11,w38],[w5,w3,w1,w203,w11,w38],[w144,w49,w5,w3,w1,w11,w38],[w42,w5,w3,w1,w11,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_86 : LevelN true s15_T 6 s15_d_6_86 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 107 [4013463812653513139,5066710211297331,12762640486167151409,2162140206984073649,6787453633397931490,3652930511028552161,16121461905966835243,1459482964426907697,2189158927511022021]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_87 : List (List Nat) := [[w42,w5,w3,w1,w11,w38],[w5,w53,w3,w1,w11,w35,w38],[w42,w5,w3,w11,w35,w38],[w5,w3,w11,w35,w76,w38],[w144,w5,w3,w11,w35,w38],[w204,w5,w3,w11,w35,w38],[w5,w53,w3,w11,w35,w38],[w413,w5,w3,w11,w35,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_87 : LevelN true s15_T 6 s15_d_6_87 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 233 [2678271966199153510,17738299892668568149,14280656006479525449,17753594520406227401,17705252395932872989,932574062158656251,7052464054266744269,2530456396829043558,7052464053461410271,16083231669676586598,821263070794836065,7111904109404512866,2159013581223540246,7356307930542879414,15836378079945225771,15428758059177373110,12786477576355165618,9201168441912208226,2157982056341446134,8205319242840484854,1564352299138135472,797519200860074463,13093764776179420939,2818679608054235088,1612893817654354102,13093753460456363659,5]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_d_6_88 : List (List Nat) := [[w5,w3,w11,w35,w88],[w414,w5,w3,w1,w11],[w5,w3,w1,w415,w11,w38],[w5,w3,w1,w416,w11,w38],[w110,w5,w3,w1,w11,w38],[w205,w102,w5,w3,w1,w11,w38],[w5,w3,w1,w211,w11,w38],[w146,w102,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6_88 : LevelN true s15_T 6 s15_d_6_88 := levelStep_fast (nl := 285) (nx := s15_x_5) (decHints s15_P 164 [17478318549832441435,12817840605289760285,1288150525105017317,16149382590321779230,1225827167056125473,2677007422547427873,2745900961929115189,5980840110793556064,13372156922566092066,1153108860709696849,361983857304657712,8644384619772471141,5855825232503666278,1895]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_6 : List (List Nat) := ((((((s15_d_6_0 ++ s15_d_6_1) ++ (s15_d_6_2 ++ (s15_d_6_3 ++ s15_d_6_4))) ++ ((s15_d_6_5 ++ (s15_d_6_6 ++ s15_d_6_7)) ++ (s15_d_6_8 ++ (s15_d_6_9 ++ s15_d_6_10)))) ++ (((s15_d_6_11 ++ s15_d_6_12) ++ (s15_d_6_13 ++ (s15_d_6_14 ++ s15_d_6_15))) ++ ((s15_d_6_16 ++ (s15_d_6_17 ++ s15_d_6_18)) ++ (s15_d_6_19 ++ (s15_d_6_20 ++ s15_d_6_21))))) ++ ((((s15_d_6_22 ++ s15_d_6_23) ++ (s15_d_6_24 ++ (s15_d_6_25 ++ s15_d_6_26))) ++ ((s15_d_6_27 ++ (s15_d_6_28 ++ s15_d_6_29)) ++ (s15_d_6_30 ++ (s15_d_6_31 ++ s15_d_6_32)))) ++ (((s15_d_6_33 ++ s15_d_6_34) ++ (s15_d_6_35 ++ (s15_d_6_36 ++ s15_d_6_37))) ++ ((s15_d_6_38 ++ (s15_d_6_39 ++ s15_d_6_40)) ++ (s15_d_6_41 ++ (s15_d_6_42 ++ s15_d_6_43)))))) ++ (((((s15_d_6_44 ++ s15_d_6_45) ++ (s15_d_6_46 ++ (s15_d_6_47 ++ s15_d_6_48))) ++ ((s15_d_6_49 ++ (s15_d_6_50 ++ s15_d_6_51)) ++ (s15_d_6_52 ++ (s15_d_6_53 ++ s15_d_6_54)))) ++ (((s15_d_6_55 ++ s15_d_6_56) ++ (s15_d_6_57 ++ (s15_d_6_58 ++ s15_d_6_59))) ++ ((s15_d_6_60 ++ (s15_d_6_61 ++ s15_d_6_62)) ++ (s15_d_6_63 ++ (s15_d_6_64 ++ s15_d_6_65))))) ++ ((((s15_d_6_66 ++ s15_d_6_67) ++ (s15_d_6_68 ++ (s15_d_6_69 ++ s15_d_6_70))) ++ ((s15_d_6_71 ++ (s15_d_6_72 ++ s15_d_6_73)) ++ (s15_d_6_74 ++ (s15_d_6_75 ++ s15_d_6_76)))) ++ (((s15_d_6_77 ++ (s15_d_6_78 ++ s15_d_6_79)) ++ (s15_d_6_80 ++ (s15_d_6_81 ++ s15_d_6_82))) ++ ((s15_d_6_83 ++ (s15_d_6_84 ++ s15_d_6_85)) ++ (s15_d_6_86 ++ (s15_d_6_87 ++ s15_d_6_88)))))))
set_option maxRecDepth 16384 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_0 s15_l_6_1) (LevelN_append s15_l_6_2 (LevelN_append s15_l_6_3 s15_l_6_4))) (LevelN_append (LevelN_append s15_l_6_5 (LevelN_append s15_l_6_6 s15_l_6_7)) (LevelN_append s15_l_6_8 (LevelN_append s15_l_6_9 s15_l_6_10)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_11 s15_l_6_12) (LevelN_append s15_l_6_13 (LevelN_append s15_l_6_14 s15_l_6_15))) (LevelN_append (LevelN_append s15_l_6_16 (LevelN_append s15_l_6_17 s15_l_6_18)) (LevelN_append s15_l_6_19 (LevelN_append s15_l_6_20 s15_l_6_21))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_22 s15_l_6_23) (LevelN_append s15_l_6_24 (LevelN_append s15_l_6_25 s15_l_6_26))) (LevelN_append (LevelN_append s15_l_6_27 (LevelN_append s15_l_6_28 s15_l_6_29)) (LevelN_append s15_l_6_30 (LevelN_append s15_l_6_31 s15_l_6_32)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_33 s15_l_6_34) (LevelN_append s15_l_6_35 (LevelN_append s15_l_6_36 s15_l_6_37))) (LevelN_append (LevelN_append s15_l_6_38 (LevelN_append s15_l_6_39 s15_l_6_40)) (LevelN_append s15_l_6_41 (LevelN_append s15_l_6_42 s15_l_6_43)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_44 s15_l_6_45) (LevelN_append s15_l_6_46 (LevelN_append s15_l_6_47 s15_l_6_48))) (LevelN_append (LevelN_append s15_l_6_49 (LevelN_append s15_l_6_50 s15_l_6_51)) (LevelN_append s15_l_6_52 (LevelN_append s15_l_6_53 s15_l_6_54)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_55 s15_l_6_56) (LevelN_append s15_l_6_57 (LevelN_append s15_l_6_58 s15_l_6_59))) (LevelN_append (LevelN_append s15_l_6_60 (LevelN_append s15_l_6_61 s15_l_6_62)) (LevelN_append s15_l_6_63 (LevelN_append s15_l_6_64 s15_l_6_65))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_6_66 s15_l_6_67) (LevelN_append s15_l_6_68 (LevelN_append s15_l_6_69 s15_l_6_70))) (LevelN_append (LevelN_append s15_l_6_71 (LevelN_append s15_l_6_72 s15_l_6_73)) (LevelN_append s15_l_6_74 (LevelN_append s15_l_6_75 s15_l_6_76)))) (LevelN_append (LevelN_append (LevelN_append s15_l_6_77 (LevelN_append s15_l_6_78 s15_l_6_79)) (LevelN_append s15_l_6_80 (LevelN_append s15_l_6_81 s15_l_6_82))) (LevelN_append (LevelN_append s15_l_6_83 (LevelN_append s15_l_6_84 s15_l_6_85)) (LevelN_append s15_l_6_86 (LevelN_append s15_l_6_87 s15_l_6_88)))))))
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_6 : 712 = s15_d_6.length := by decide +kernel
def s15_d_7_0 : List (List Nat) := [[w2,w5,w3,w1,w232,w11,w38],[w5,w3,w1,w232,w11,w38],[w238,w5,w3,w1,w11,w38],[w14,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_0 : LevelN true s15_T 7 s15_d_7_0 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 240 [17510262911444857027,7763136175627031392,9241460412387689547,12682333584195054923,3515122971853257136,457198635264281544,3712857852213750616,9526631346521781096,3678368609936130949,17321479643895072387,2273018146542739537,12914273347213767015,3684792232138518071,7718749623639331059,16393915761343301304,1094648172275730053,2895573918247168186,9439598841624929570,2319408651039459532,16221438311522296370,7713]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_1 : List (List Nat) := [[w2,w5,w3,w1,w11,w15,w38],[w5,w3,w1,w11,w15,w38],[w16,w5,w3,w1,w11,w38],[w17,w2,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_1 : LevelN true s15_T 7 s15_d_7_1 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 190 [2162576038540018432,3400217835570409987,12682192489201814281,2233938311766884356,3317515794180534282,2513091253199897063,22648703368044059,85007306448597072,505843521482136320,12762651721756181760,1980487751831068163,5424269222548070524,843009052023390388,3675107770248508216,17523559073670455539,12961905854139536337,12735932565252410160,61680]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_2 : List (List Nat) := [[w17,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w11,w38,w36],[w5,w3,w1,w11,w38,w36],[w96,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_2 : LevelN true s15_T 7 s15_d_7_2 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 262 [2170768163348808226,1432797940710265412,17429527228470989346,2464280448690164226,16222569004911374595,2106509468017700385,11185168940612682227,4631034467148051361,13403894716024025555,9371851391983698756,3461861559706517071,11547125927766186547,13448363773219479871,5563303768258286740,4830466074188395731,11078660595618271309,7059763854332104799,17985564485061009241,832929575311743781,3701100526819209955,3675809268519609171,14568052099820776690,16404813160791818146,13373919988822700745,163158457]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_3 : List (List Nat) := [[w252,w2,w5,w3,w1,w11,w38],[w2,w18,w5,w3,w1,w11,w38],[w12,w2,w5,w3,w1,w11,w38],[w2,w246,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_3 : LevelN true s15_T 7 s15_d_7_3 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 278 [12725840713027351451,831398538591355652,15243333712716434176,3112895209261964080,4521846680197903155,17994618917518260659,2458407603583198152,17335184576107529216,100187770410021041,13166329633033947952,20741976799003776,830988070185879220,6883990559509602059,2531023313965023415,9253493157976342592,7746261769444192256,17366710165333616747,4613573055260081939,17293987427136331584,5450678346263300261,10055276022993060771,12002000987555044120,3720055799412363675,15124225543438448312,9820578667480659016,11201772]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_4 : List (List Nat) := [[w178,w2,w5,w3,w1,w11,w38],[w2,w5,w1,w11,w50,w38],[w103,w2,w5,w1,w11,w38],[w2,w5,w1,w11,w38,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_4 : LevelN true s15_T 7 s15_d_7_4 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 277 [12912102245334758201,7747091516761486153,4919553950081923179,15344064860313269944,14142342525796033273,9819054143795653445,12965071681692760127,13316945226972013367,8870996684582522676,4632809380285669131,53700418968765616,5404465501722839359,807005009304582987,13019990042394431071,3468686799663008244,5417974401443512387,157115814418423600,8979470650031878915,13244065594330513419,859337752363184128,87736015453552816,501220738797342896,12892116933261556555,12083351317306344452,5404465455561417775,1004307870874864459,209723]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_5 : List (List Nat) := [[w105,w2,w5,w1,w11,w38],[w2,w5,w3,w1,w11,w90,w38],[w240,w2,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_5 : LevelN true s15_T 7 s15_d_7_5 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 262 [5635186406796313395,12962376727255790392,11727740878858793780,17492801901259455020,12230011501127085078,17428971679291279802,12744973653142729457,91748537757392648,594545539404969984,17314966191093661440,53016183133177878,2840072770277339291,50501960821076491,12461663028883009611,12750348489112722187,9319635718984740976,1012137771008559104,7374798028055544735,16109480995808442133,17735443037682342544,13311787961037316961,5094815312130116539,13421565521153724296,11478346072698613563,8041723496261979077,36507943093]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_6 : List (List Nat) := [[w247,w2,w5,w3,w1,w11,w38],[w2,w5,w3,w1,w48,w11,w38],[w2,w5,w3,w1,w11,w38,w88],[w121,w2,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_6 : LevelN true s15_T 7 s15_d_7_6 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 280 [12797852726939202353,4569916964494488377,13590513041412234044,7316233365156986891,12844155167940505942,14898726134345701817,9923817685265266622,10048290187764383643,12931788046380185483,793109489575398192,1853716748086472994,9724409867903435441,12695843135093096203,13717695131917431984,13301083253680746720,3266649060850624,1297079784023486624,4690464530772377,4614957124827963296,3460083930489748288,347022364770277872,1004498644733386907,4903068742209117021,17884650659979672175,17846109461722696649,18010722979590836082,6848743623455471909,698058743805424603]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_7 : List (List Nat) := [[w99,w2,w5,w3,w1,w11,w38],[w5,w3,w417,w1,w11,w38],[w418,w5,w3,w1,w11,w38],[w419,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_7 : LevelN true s15_T 7 s15_d_7_7 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 237 [2164490754491019744,1319417928499251,3098488638393917187,17361904495670900416,419591229776965906,699588028637601536,4764843736727329536,2315450422130647582,2440988519441498656,2315448609704910885,600342507102238,1975832293801988,4746864444712893957,9358634920152588318,237387034524518279,6371351792139324190,4612882287660490793,12889384617121153102,13301393596214456324,590514]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_8 : List (List Nat) := [[w2,w5,w3,w1,w11,w38],[w5,w3,w1,w7,w11,w38],[w5,w3,w1,w11,w420,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_8 : LevelN true s15_T 7 s15_d_7_8 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 186 [3833473417924067328,1383505530649255426,230497220913266752,3796587469848201987,52275990443853827,7748578968709935115,9223571612803512248,12683456000255506571,309341363135599796,9664170775404366622,2746635072935724667,49935113854607755,805582139770986507,2945490613788418784,1576310929493089504,45056]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_9 : List (List Nat) := [[w5,w3,w421,w1,w11,w38],[w5,w3,w1,w11,w38,w271],[w112,w246,w5,w3,w1,w11,w38],[w178,w112,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_9 : LevelN true s15_T 7 s15_d_7_9 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 268 [14469082777324233184,2603118113526390316,2162539269877408288,2451051464605454849,12683458035307373058,18229058366719436724,5348386374047985561,21110946147905611,792645629929063243,8919097351043152251,16203720621791846293,184649830999523507,3544508905819013438,1953181851015464077,5746909556189596945,13166359332446535843,14043504861429894022,12684857103039301711,12920756967342060995,9707149430509731842,7747392422053347339,13184670612642797660,4922368715623437769,45859429512]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_10 : List (List Nat) := [[w103,w112,w5,w1,w11,w38],[w105,w112,w5,w1,w11,w38],[w112,w5,w3,w1,w11,w38,w52],[w247,w112,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_10 : LevelN true s15_T 7 s15_d_7_10 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 257 [3314846003133170400,8969796076777385475,14803187200172260509,16164535845120581127,11832261665910289585,1004364818806792067,16203682082118824110,73377330167480332,3217735394538881280,8866180339435831482,6380417256560262314,1012740073075447142,3600270611004988345,13754239406799827040,7730068699175696523,6605578179865983108,13475615544572775923,13819224849396381104,18158540635777316277,12684302017652383611,16086787502290416710,13294819617194099440,6320496371901696439,13239580134749599509,4574283414790189335,17850294783050835893,278339]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_11 : List (List Nat) := [[w5,w3,w1,w11,w422,w38],[w5,w3,w1,w422,w38],[w5,w423,w3,w1,w11,w38],[w5,w423,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_11 : LevelN true s15_T 7 s15_d_7_11 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 196 [2324666923666759744,9430572940991021792,8680811770661597920,4503715591598560,16429217477503746480,9727916139620610098,2603678834938198123,2604244017776443936,12849387808487513666,3472594313851249190,2450806067623043616,2455062259419326130,12840337762135851538,3509292618743883814,1600273]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_12 : List (List Nat) := [[w5,w3,w1,w11,w38,w424],[w4,w5,w3,w1,w48,w11,w38],[w4,w5,w3,w1,w11,w38,w88],[w121,w4,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_12 : LevelN true s15_T 7 s15_d_7_12 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 236 [14088205428693426148,3500197080737209397,13288882713075909299,3128642024901019314,4900675678529858457,2469990798527213572,2500671263901428523,12876110377736219426,3117251988915497746,795733071737446187,3135271008998702536,12022088725583364266,289384386932105255,1004479325969386046,37957469330473071,1993445507638272109,15577955115230077602,11805917738053642403,727772392698087975,2685053450]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_13 : List (List Nat) := [[w99,w4,w5,w3,w1,w11,w38],[w5,w58,w3,w1,w11,w38],[w5,w58,w1,w11,w38],[w425,w5,w1,w11,w38],[w5,w125,w3,w1,w24,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_13 : LevelN true s15_T 7 s15_d_7_13 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 243 [306773085937381856,6702200690590100228,10046407823739322496,12876092786025327659,5332264938756909842,14074599850104603972,3689064028328768315,9454106970835595439,17524397799051555635,14464589795574362938,16642963821894286475,17514531882568269284,4620116180738449437,135033822398680008,9231806398594031093,338579534812037184,9272920627491300427,14721352435456456811,14652304074755325108,14700384718684956107,273649454537556160,16107951756624841731,57423286686759425,115995560978]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_14 : List (List Nat) := [[w5,w3,w1,w24,w11,w50,w38],[w103,w5,w3,w1,w24,w11,w38],[w39,w5,w3,w1,w24,w11,w38],[w5,w426,w3,w1,w24,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_14 : LevelN true s15_T 7 s15_d_7_14 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 263 [2049638619822885916,13838439060770403444,7306376934618593136,2159225470229459484,12617982744441390272,8621907831821399834,5118065438730189892,3132947816792916996,8948910603406638204,14395598735801058051,134962930603002663,2160233328279292959,6128395717100009217,18064151695248335042,8875374595730579741,3096985243668150967,5696051628919013424,12322458498988949168,18135736291443806720,2173984263055354644,4847046595714639274,12643622243699700404,5416426288987681468,12686969092640057868,1284917762818]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_15 : List (List Nat) := [[w5,w3,w1,w24,w11,w38,w143],[w105,w5,w3,w1,w24,w11,w38],[w279,w5,w3,w1,w24,w11,w38],[w5,w3,w1,w284,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_15 : LevelN true s15_T 7 s15_d_7_15 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 265 [5597879841310952106,12612897020770994762,13451893833711272136,50013140310973015,5409350549115047946,12284256618480142848,5348646221046785098,16103373709895156788,3359825995585191441,5449408575604836940,11730202103807345119,1842272135264841498,193749778623579179,3106343217277191211,16337002136017690487,11722917122008886065,77320649961290252,2476488498762285099,16438774441666806354,3324536281002347393,2788381408402387467,4477107042916183589,319000678572577]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_16 : List (List Nat) := [[w5,w3,w1,w284,w38],[w285,w5,w3,w1,w11,w38],[w285,w5,w3,w1,w38],[w129,w5,w3,w1,w11,w38],[w5,w3,w1,w24,w48,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_16 : LevelN true s15_T 7 s15_d_7_16 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 240 [9705459637083710948,7719727147960545458,360289211997663528,4468978235390951941,16158948731286192155,8680814590551928386,16158985832202502576,7944354256720527474,9707509817164196616,10388459931095548955,10774503028470330032,13260284238005600946,135014508889344184,9851672121728638463,13371951122330917003,17594229724998759090,12875838635158481754,18303155736788648624,3121926014497446842,9163465432305380197,1304639472564642370,2157754972187435]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_17 : List (List Nat) := [[w5,w3,w1,w24,w11,w38,w88],[w121,w5,w3,w1,w24,w11,w38],[w99,w5,w3,w1,w24,w11,w38],[w427,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_17 : LevelN true s15_T 7 s15_d_7_17 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 241 [12010897116428204663,14371759410731418079,31545703014038128,1441275043536541970,11586253631147375220,2604288029403534207,12067298064188709802,837845934090648314,11029908167183738127,13766509188680939425,389099718363838323,15140524390149801735,8002452521642801015,8082556913333433022,31545175283822927,2482093037122693906,2455555171610141186,2166761585097837330,16293480439298033256,8088588929]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_18 : List (List Nat) := [[w428,w5,w3,w1,w11,w38],[w142,w5,w3,w1,w11,w38],[w9,w5,w125,w3,w1,w11,w38],[w9,w5,w3,w1,w11,w50,w38],[w103,w9,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_18 : LevelN true s15_T 7 s15_d_7_18 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 282 [479251641953024,9347250842302422529,16170035607960063200,6985678903242411937,17466848519443914224,9836480739810485021,9981868394594875499,9180576293482694808,7523378469910828279,9378970300422151016,14685165274970195968,14648037045193220098,16959637784355392460,8641241536689855467,3998273220602527723,2307814099032064768,13945255534442954614,2051139485764249585,8610521263255273927,8608278397176866165,434452193533247967,8778719687950731399,13196705756798674379,2306537638573296333,8631933573168363985,8418000336812]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_19 : List (List Nat) := [[w9,w39,w5,w3,w1,w11,w38],[w9,w5,w426,w3,w1,w11,w38],[w9,w5,w3,w1,w11,w38,w143],[w105,w9,w5,w3,w1,w11,w38],[w9,w279,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_19 : LevelN true s15_T 7 s15_d_7_19 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 312 [2489223868106637862,12691894770783486839,5674167559074684938,13071231160718977860,13248441544072936638,16969202668803946426,16103610156838271167,15817546220510378305,3111990862481972072,15337885656496996651,13055050810611436354,13796737145272647533,14825215270514126522,11029597076810905800,9225061497705589601,12815215566053824747,9796713812713545214,2160174344013868011,13192483627299486213,4051131640526351486,14142080536304308703,5899545042025823666,13544102949551202164,11745445848069094591,11872265704454553626,13744631713965077706,10736219285786487469,1347336052053422088,12741895771542720768,13069084344791555774,3137843370796119934,10366032740287744811,900528]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_20 : List (List Nat) := [[w9,w5,w3,w11,w38,w52],[w9,w5,w3,w1,w48,w11,w38],[w9,w5,w3,w1,w11,w38,w88],[w121,w9,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_20 : LevelN true s15_T 7 s15_d_7_20 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 249 [7501697048969241941,4271774753410803841,9847238811609433780,5722747348216424586,18076186793673190392,7949380046995195165,13404434304184163830,6131921795074223101,2477739273047553909,9615211966664120,5599992127252323090,4746770973317772508,6224502293397773808,15814237324069004763,178574982823507931,9225061441136595232,16088906084872857361,8576575502078670689,7094593411624691045,4886887298427814322,6368617552438162388,14990810933289137510,15540358366441253539,15081739559891]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_21 : List (List Nat) := [[w99,w9,w5,w3,w1,w11,w38],[w12,w18,w5,w3,w1,w11,w38],[w12,w18,w3,w1,w11,w38],[w12,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_21 : LevelN true s15_T 7 s15_d_7_21 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 201 [10817072843066994784,16102384067151254599,15428758884136647521,627907784913409398,2143063748736366032,13824781467550952300,297378806293540478,1315658189653418241,1306609060047609874,6774856544851985428,2315446199103914498,153651390368047138,4468978235390952418,9603417489014811,16149908409244598850,12826288602757466146,1]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_22 : List (List Nat) := [[w304,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w72,w11,w38],[w5,w3,w1,w72,w11,w38],[w5,w3,w1,w11,w38,w154]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_22 : LevelN true s15_T 7 s15_d_7_22 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 293 [807606829981118944,3756881699336770355,15207248786112056115,16103766159446890441,2531075913219776097,11382318029686833923,4476773790577074209,292288751183484968,2355394703512445572,3319859369680644158,13288865120912115378,13263795955022792374,2159483846593525782,8205402393427338007,5124516594942079602,2158933036629499425,6378614564599543895,8205430321092890914,7899518792192041239,9736203918669686490,8205289609962275297,1905549437599555769,16073664906275127601,1519527127230061425,2310944821031866913,34]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_23 : List (List Nat) := [[w330,w5,w3,w1,w11,w38],[w18,w3,w1,w11,w32,w38],[w178,w18,w5,w3,w1,w11,w38],[w27,w18,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_23 : LevelN true s15_T 7 s15_d_7_23 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 203 [17461073826914900770,13405829479048333085,801097448827796896,16293480164737802782,2171262915585367822,2315446220545205728,41571689109250078,10264230218524004897,1222478741207804779,2189276178408358946,1263011141714739563,16088055517448418225,12733842335100637313,9706460827756989239,108613109754568712,1405649922110333451,6949581306459063040,12734334624151917835,17906506422754476168,739357]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_24 : List (List Nat) := [[w18,w5,w3,w1,w50,w38],[w39,w18,w5,w3,w1,w38],[w105,w18,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w11,w90,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_24 : LevelN true s15_T 7 s15_d_7_24 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 235 [17343978656559669248,1203039492759496477,8120183669559859986,2023254244415970332,81662974981341663,8467294066458521611,2170849498194030609,2486798482177019428,3971596679859154465,16221590971568821730,2166250181451514033,1407407806492832291,1267796230092562963,2085874171252317688,3679968807453466096,16234373236070223888,853700071217634802,3175319341401968650,153775931062878737,2323864769867620648,2341908167996350944,257]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_25 : List (List Nat) := [[w18,w5,w3,w1,w11,w38,w52],[w18,w5,w3,w1,w38,w88],[w121,w18,w5,w3,w1,w38],[w5,w429,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_25 : LevelN true s15_T 7 s15_d_7_25 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 214 [16096251417158463857,1977607100411483505,1326061557986245393,7740535600071171858,9358276291403976984,9358215601167437589,16081817782476869891,1809866646058242193,1302105441422184927,8791156158646784530,16070885280778909402,1224991193289524353,5629921759043591665,2487642907107151396,15711828410540077601,423652873048047011,16437578868996582916,3315217786141482497,269656326274024194,2062046115886]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_26 : List (List Nat) := [[w105,w5,w3,w1,w11,w32,w38],[w430,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w11,w38],[w5,w21,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_26 : LevelN true s15_T 7 s15_d_7_26 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 233 [11664367714494948426,16071726402884935154,3665947691560469649,198163606285890016,2162735258032705552,2402788674714829611,22025434107613664,74592166020679140,2315413227159720208,5918410667565654050,4768819441660204002,2355980786821120738,2458422795642667298,9358533089462067745,10511344472146364620,145525861580147909,4468415268202087424,13288185127294447107,7681]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_27 : List (List Nat) := [[w5,w3,w1,w160,w11,w38],[w5,w3,w1,w11,w38,w253],[w331,w5,w3,w1,w11,w38],[w12,w33,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_27 : LevelN true s15_T 7 s15_d_7_27 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 215 [6374711924672168043,614380827434244134,16068968678250526470,9808286461064230801,1557356892684288,7456151046687384583,8348119003611295857,11648874868898861057,833692628290717979,256708593268556078,1952813044011696144,79687490044033367,16146776996370776080,2162205972599173206,11033221062541050343,2729417897800769025,16149382563748765728,129417420321]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_28 : List (List Nat) := [[w178,w12,w5,w3,w1,w11,w38],[w12,w27,w5,w3,w1,w11,w38],[w12,w5,w3,w1,w50,w38],[w12,w39,w5,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_28 : LevelN true s15_T 7 s15_d_7_28 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 204 [1153240447564623881,7740436042217452532,5661551546656107304,13283681499879683092,11137929170301256118,4905620749050687771,12817432044768194996,5404320309616445367,13339081555480752128,16149908842300750000,2157516820231491057,3316909921963990810,8637916180899557384,2164365556828883168,9934973879363437031,2458404310071800288,4621078079263956482,11664044309228957186,16117001717558796324,16073446154810957713,95905]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_29 : List (List Nat) := [[w105,w12,w5,w3,w1,w11,w38],[w12,w5,w3,w1,w11,w38,w52],[w12,w5,w3,w1,w38,w88],[w121,w12,w5,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_29 : LevelN true s15_T 7 s15_d_7_29 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 243 [255049247577993216,115437675455905795,2162434402845072888,72071483411374559,13873653044526205696,16185937773483065348,1873545823520431602,13138507994955758449,11282044381584235365,6960627643363375895,1637034404102659952,11664169564009693576,3034846680952714678,12759121613416848256,12816975287767770997,130042541034111489,4468039299196912734,12889443358357966340,2306586436411726593,2458965976930590896,819392392127869664,2157349196858763168,1623776563258]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_30 : List (List Nat) := [[w5,w431,w1,w11,w38],[w432,w5,w3,w1,w11,w38],[w432,w5,w1,w11,w38],[w5,w3,w1,w11,w38,w433],[w105,w33,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_30 : LevelN true s15_T 7 s15_d_7_30 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 268 [12818410022932201476,145434679340714756,16149415820542783776,154586046474166817,306582533895823902,12696525043306652676,3684560268981437232,1759519871181467824,3509011143779942914,2180380081951804210,16434217886313252530,829194524661244965,1373618974940538987,7716106619378077984,2450277133526896977,3652946076110037505,9956474826029932849,3593909955748294818,16234371377758489345,281548270082723]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_31 : List (List Nat) := [[w178,w5,w3,w1,w11,w38],[w273,w5,w3,w1,w11,w38],[w5,w3,w1,w321,w11,w38],[w5,w3,w1,w11,w434,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_31 : LevelN true s15_T 7 s15_d_7_31 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 235 [13079345060514075668,1193501323470542514,12792111662966627906,1261484068817670577,2248475110419807035,3833465646381080113,16078748101818385202,16077345114215954097,1232756643564631264,1950390903465130811,7748076889368629531,13139370283956202376,12770945964868900230,17537126329415657091,4268023879979535133,4268023839664595681,6031465661338099985,1161490961299412283,575899868814381792,3314963798435364869,131076]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_32 : List (List Nat) := [[w435,w5,w3,w1,w11,w38],[w246,w5,w3,w1,w26,w11,w38],[w27,w246,w5,w3,w1,w11,w38],[w5,w125,w3,w1,w11,w38,w167],[w5,w3,w1,w11,w50,w38,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_32 : LevelN true s15_T 7 s15_d_7_32 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 278 [2459002924662129186,2451051464607081763,16331136631999957826,16221440156775817649,3875542291047325217,72235212769481472,9272912430309018528,9707662428137539256,1232608716008229003,10032392394259902890,12793472584507493137,3459727183942062513,13310538279520261733,13912969730659498120,2388000173775920668,3666296288814833728,144832880545202224,1964063881765702849,1232601811183735220,12703813468350782513,2049614751274336705,2308970161508958663,12816993967238349232,2025214314001662987]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_33 : List (List Nat) := [[w103,w5,w3,w1,w11,w38,w167],[w39,w5,w3,w1,w11,w38,w167],[w5,w3,w1,w11,w38,w167,w143],[w105,w5,w3,w1,w11,w38,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_33 : LevelN true s15_T 7 s15_d_7_33 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 265 [1982069648677160060,12761966256858444059,8938242301758569475,5556067652663671819,13959417751056645169,1711842985565145034,1275041091329016897,12759237733178769835,2160233740062761251,1246703364026839547,13234796909659435057,12299623808895099162,4666256541737358266,2159811996131871049,11064283878776647708,10448634344331843613,302578561512092081,16116487824331767952,16076603313172320961,10609236907593929665,4299331896330093571,10389867223959462289,88826012145793355,604929]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_34 : List (List Nat) := [[w5,w324,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w167,w88],[w121,w5,w3,w1,w11,w38,w167],[w5,w3,w1,w436,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_34 : LevelN true s15_T 7 s15_d_7_34 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 230 [3705113600325845732,3671334346704495443,4229406937409848115,7748082738955149102,2158844762526549688,1482878454702644076,10491435019143084308,77174826672691569,648591882910238978,1950544709832221248,4621011945076232625,1232035356712444960,15679028154272440089,5265192857648635411,4765443794667709022,16299092348618455070,5938881361059389617,153707199172084706,2236706]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_35 : List (List Nat) := [[w437,w5,w3,w1,w11,w38],[w96,w178,w5,w3,w1,w11,w38],[w178,w5,w3,w327,w1,w11,w38],[w329,w178,w5,w3,w1,w11,w38],[w178,w5,w153,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_35 : LevelN true s15_T 7 s15_d_7_35 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 216 [31620718001143808,16437577889000710224,8150962056491970049,18055099138686611847,1772379619085351965,12402334590899712441,11223497335207243673,2159806548080038713,12878502635503483356,1020910409502121106,3144586578016179,2202790955822296619,1232626305315238584,3139521173800980804,13301730173252657048,692036396367026966,10795655612053019792,2174000701203548539,3264298246392722320,3133693844006231851,3117533351686754783,1952358392277801278,41091862827]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_36 : List (List Nat) := [[w5,w153,w3,w1,w11,w38],[w178,w5,w3,w1,w138,w11,w38],[w5,w3,w1,w138,w11,w38],[w142,w178,w5,w3,w1,w11,w38],[w330,w178,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_36 : LevelN true s15_T 7 s15_d_7_36 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 278 [4584416155240956723,17491543206069611309,2158158682614651165,3684792232131638189,3728169017035408195,13677958931108721363,15122853538187517426,13601397601580490239,3416380029219446258,16275774986691905670,12976061482961240754,16275795876754143362,1275276389418971828,13296517838617121857,13288811978479577990,17755081475940166534,17537126273581080093,18005918586684603933,14852294034900102685,9693487386226188767,16275840522795218566,5212958354181129775,17428683296433595435,6670941415986987698,9806899430808296953,9714791748460321432,10804662819473469289,1193903092698378719,2157645463067300282,13335588534302638479,4436575458377719696,1806385596419137305,1]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_37 : List (List Nat) := [[w178,w5,w3,w1,w11,w179,w38],[w5,w3,w1,w11,w179,w38],[w331,w178,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w314,w11,w38],[w5,w3,w1,w314,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_37 : LevelN true s15_T 7 s15_d_7_37 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 236 [16081072994927107857,1225148362753930737,3110602044753193761,12879153502414041521,1290790495842960834,1112915782202687812,16146164087940725550,16147499716152676511,1301822042166788532,17428805152924879121,10455829874427533470,1698668359929945856,1914480637607251977,13673685700401291025,1306326651838078450,1457830453170003737,1153730041076691243,2168518602268934879,13673685700165308740,17573673705150791106,153718370382047517,2675667190328451634,4477107161610257119,2345356239396]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_38 : List (List Nat) := [[w178,w5,w3,w1,w26,w11,w38],[w178,w27,w5,w3,w1,w11,w38],[w178,w5,w125,w3,w1,w11,w38],[w178,w5,w3,w1,w11,w50,w38],[w178,w103,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_38 : LevelN true s15_T 7 s15_d_7_38 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 273 [17710782002208410507,17708910237478240301,6659566054824169517,9839034520584979167,12780208076674849931,13236839312618754481,255450855765670807,13140973706154997040,12990273038044935510,11029626765550405766,1231836050586372273,3459646391016500002,2306629537865261003,1282422465933611468,6646776591451886001,7492267804930880737,10426413876802231079,3098634884999208731,6666437619339157275,4734602819648127455,1950359567079682497,2004152377817170655,10426029606499356958,12407420344957864715,8944151799728366047,16105186740138154876,6852667853632552706,1567728860995376892]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_39 : List (List Nat) := [[w178,w39,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w11,w38,w143],[w178,w105,w5,w3,w1,w11,w38],[w178,w5,w3,w1,w11,w90,w38],[w178,w240,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_39 : LevelN true s15_T 7 s15_d_7_39 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 299 [3310585611820380705,16275854023000727825,2377912637198914811,17443249584893663922,1735032505728315693,1567782270386954062,10376455367592959761,1786185355368406515,4614219581940797696,2098107472308972105,13335467543986738324,4259025455205550467,1243908330635932569,11376619957124378771,12196954589639999820,1771905729546404319,10461283151051092409,1421200227470844857,6225607588374142737,12280642699599874,7748637969777602569,9313923533712318235,2004433839763430168,9807462373762030619,2409873382173645201,7376282520416284946,1567652085397323813,16073774647419474655,403774466]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_40 : List (List Nat) := [[w178,w5,w3,w1,w11,w38,w52],[w178,w5,w3,w1,w11,w38,w88],[w178,w121,w5,w3,w1,w11,w38],[w5,w438,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_40 : LevelN true s15_T 7 s15_d_7_40 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 209 [16098502598505249041,9816582298682355425,9343374139132773461,10706345212973261115,12804215093152898875,4259025445108914195,17428824806685446424,2454902842814179217,3321714873699700740,16251540047379305620,653341079373955623,10554519007498477040,11620484482244608432,3321424177546768667,16429199885317576986,73377089063683250,72404024870285584]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_41 : List (List Nat) := [[w439,w5,w3,w1,w11,w38],[w439,w5,w1,w11,w38],[w5,w3,w440,w11,w38],[w5,w3,w1,w11,w441,w38],[w5,w3,w1,w441,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_41 : LevelN true s15_T 7 s15_d_7_41 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 197 [5995253405214573796,1383453028698489635,3711867053396733924,1383514601587683763,2180552814111064497,4698295730919978675,4819198201145962910,12759174595344775390,16229630628536062899,145291682729172482,85006576804619310,2162028473429065733,4612248972675842049,16171027881739412480,13165060818028703762,16857875]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_42 : List (List Nat) := [[w442,w5,w3,w1,w11,w38],[w442,w5,w3,w1,w38],[w180,w5,w3,w1,w11,w38],[w5,w3,w1,w443,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_42 : LevelN true s15_T 7 s15_d_7_42 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 243 [3612452196192502306,2459033725751636562,9359643593555467841,1306239652824877835,2458422410164183582,801836731318018578,12734101948956418482,5545597678629254,16989130628329915568,3310720899581958192,3310747017548787970,338124212164288306,795883453433793310,207002217447733248,5412768957365504902,13531272341329806512,2315450458918882048,5918325853739040288,2675666090807415298,16293683849301206304,37521404862979]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_43 : List (List Nat) := [[w444,w5,w3,w1,w11,w38],[w445,w5,w3,w1,w11,w38],[w192,w5,w3,w1,w11,w38],[w446,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_43 : LevelN true s15_T 7 s15_d_7_43 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 257 [361695348025999360,3164415940035842,16144009141113970704,12428464933052735921,10710688973011492359,5426925738288930724,16152534737634243987,11872808051834626225,340753677244124299,342278725719744587,52592637660938416,13079913997746168585,8865250634329732279,8890719156240590768,13293368479811055886,9477465237809032071,12932991998930486139,3312318891651791751,2512887843230244722,3615021467640799786,12898363355445469218,3611939891939516908,16293683832122520098,1]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_44 : List (List Nat) := [[w5,w3,w1,w11,w309,w38],[w447,w5,w3,w1,w11,w38],[w5,w3,w1,w315,w11,w38],[w5,w3,w1,w11,w38,w310]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_44 : LevelN true s15_T 7 s15_d_7_44 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 222 [17501014668823392736,6404151772555821613,5764695994530811904,85007306447549616,15145025005829495552,2162009303427347168,18303158514705262252,8286678154295553024,3324464821237676923,2319408651080687422,5909570585941581861,2166832282900702386,8908985250045105122,16114585213820709059,5328371863743275425,12932993167429773241,10039378248761316151,13365444307013122240,10037269409050445752,3677385429751663513,3]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_45 : List (List Nat) := [[w311,w5,w3,w1,w11,w38],[w27,w5,w3,w1,w48,w11,w38],[w27,w5,w3,w1,w11,w38,w88],[w121,w27,w5,w3,w1,w11,w38],[w99,w27,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_45 : LevelN true s15_T 7 s15_d_7_45 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 274 [15195993063567868723,2535580684769243706,7371299914677105375,11142646409961004876,7594412903064396713,2512774583120796043,12932943447126443895,2355412329277033264,9453864311631612690,821074648988086279,3108753353487071,9380429177120929968,217045318141870087,3665653577542564670,7279230382682636293,2308972256625372656,3678069470015458083,7373237252012345355,2512914725294092469,17343811942571050873,16180026135382800925,3310286683152824497,362068079593652355,14565449521376725760,13308438762569728006,39125053754862616]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_46 : List (List Nat) := [[w19,w5,w3,w1,w11,w38],[w103,w5,w125,w1,w11,w38],[w103,w5,w3,w1,w11,w38],[w5,w3,w1,w345,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_46 : LevelN true s15_T 7 s15_d_7_46 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 224 [2589208240587298,11758318085497291301,11166900241953722368,103633355024760866,806952671950799390,151345315317882882,9044446587006466,3082567443632226305,8481503011004702,31613304899108928,2162573345591386192,1276701362610796460,9535102812037600,2218917827570222866,9304439316410478064,166633559339565791,13596965421741638144,5787162968116637180,144382566701469730,2]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_47 : List (List Nat) := [[w5,w3,w1,w11,w38,w293],[w294,w5,w3,w1,w11,w38],[w5,w125,w1,w11,w50,w38],[w5,w125,w1,w11,w38,w143]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_47 : LevelN true s15_T 7 s15_d_7_47 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 170 [11905490230309344,9535252063067666,1171744117714238978,153159840787615761,17447582544330620962,2468780896348673069,3459611287277937954,16286438979004289247,2319408654878711313,2171270621573538078,4818577694546583584,2315446220545351204,12649518443021852702,1864523307861968888,14844164900035565792,3]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_48 : List (List Nat) := [[w105,w5,w125,w1,w11,w38],[w5,w125,w3,w1,w11,w38,w52],[w198,w5,w3,w1,w11,w38],[w5,w3,w1,w50,w90,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_48 : LevelN true s15_T 7 s15_d_7_48 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 246 [217548272150184675,12911239603221967616,5848644336874691,216228938814337761,3312415187877757200,14286226264375996867,3665871914666842108,1171744242089639102,16069426237425203985,4818593976560584514,2067467561438556437,4949456865764442641,16106048699625054208,2356919445952002370,16119559479831343584,1277055129696992322,13218559443709583435,206915010625740288,338579534812131771,1981094413631254603,2193781419497533451,135585043525268192,360294008919089022,382814176469780224,2062040302878]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_49 : List (List Nat) := [[w240,w5,w3,w1,w50,w38],[w296,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w50,w38,w52],[w5,w3,w1,w48,w50,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_49 : LevelN true s15_T 7 s15_d_7_49 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 289 [969782802411698,963501425794164599,16076750059352404144,49559533257169922,17728139658366615639,12826257560432953179,8581141926451871828,8595964636276534774,16076754937781518182,5421776155440168194,1974660718632830128,2159123609586435847,17415921655568267096,1665119953337722157,5971550102389218065,6294654983727678212,13092447287994578518,504966886998353781,5971618836499633585,1526146811263528438,795730746747089008,16191127038581546487,1950252155692985840,16298720780260241691,834623817748885521,1657448572871398111,12731693738998044443,432]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_50 : List (List Nat) := [[w99,w5,w3,w1,w50,w38],[w254,w5,w3,w1,w11,w38],[w22,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_50 : LevelN true s15_T 7 s15_d_7_50 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 200 [17933465523185382112,2193781840405004348,8606886867026776544,5372844902951673969,6426953328490560073,12691520973383998235,5404321868100652801,1692221464162336927,5411515932416049631,337771140284941488,72087356434350096,13074848981916320176,147307117774450160,13714269053914319646,8779705020442677472,16153839849713033227,219269054102438780,12805973643224942339,2816]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_51 : List (List Nat) := [[w5,w125,w3,w1,w11,w38],[w5,w3,w1,w348,w11,w38],[w5,w3,w1,w11,w38,w255],[w448,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_51 : LevelN true s15_T 7 s15_d_7_51 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 249 [2444524273956684322,5918295411564601630,207730929439998946,224654331895481118,8121756457816730672,2013159584423149684,22556825497055283,2164755739530276871,8458288255663368902,1869845997311953761,6513635638840064,10500735278763604241,1152939109732977556,72096077800747059,10768583417711792400,2377918200186362123,1598197326749376768,4391009980290978272,1288062967869344512,135136099398713753]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_52 : List (List Nat) := [[w103,w39,w5,w1,w11,w38],[w103,w5,w3,w1,w11,w38,w52],[w60,w5,w3,w1,w11,w38],[w5,w3,w1,w280,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_52 : LevelN true s15_T 7 s15_d_7_52 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 264 [9048844401504770,8710566608078241793,16293480164737802782,6225605395304384625,266126920439656823,12926139554247436039,17418193274793828848,1997091105366885933,16069691564061055835,1232510394050479714,12836011742727396187,8515732380209766468,6321786784937698015,16115618830006476834,12758999971629235042,12687167552880320004,18064256964333651962,12768036936294062877,2477787956234963716,2306420677471324929,337805300237479409,5048107983208608944,16116995483296839670,381398915570406418,2326954869451150512,8898940100254236718,8277441370688651809,137994156208]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_53 : List (List Nat) := [[w5,w3,w1,w11,w38,w297],[w105,w39,w5,w1,w11,w38],[w39,w5,w3,w1,w90,w38],[w240,w39,w5,w3,w1,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_53 : LevelN true s15_T 7 s15_d_7_53 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 245 [3054599408911581259,16941962434092855297,12703318715969651681,13792342597173764,1257312510634229809,1306348527305037086,153125475716235808,3635213251241976336,250851872224801503,76568284103013087,72353787314966814,10083646955667394611,17311297802634006907,144695800512935725,16149943449466982942,2164105923180329842,8277543552996473521,8897268843015184903,2675741970027905281,16285618021151727406,12817898621449265682,512873226686214144,33054354575371]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_54 : List (List Nat) := [[w39,w5,w3,w1,w11,w38,w52],[w39,w5,w3,w1,w48,w38],[w99,w39,w5,w3,w1,w38],[w379,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_54 : LevelN true s15_T 7 s15_d_7_54 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 248 [3311858154914836865,8277353455062159862,517340089693180177,8919148145017819666,16076362626201305567,12806849392920935794,3310562453960637205,1362107942080471447,12962046988691374594,801114403193708064,17960882783040506624,801097610058392184,76843915036197040,2171441865197543202,6774402160630309345,2305939963537294047,148654110082605086,6773943243661178686,12890165380938404097,9430303779467582466,3107856195998199286,1244036087599399344,3111190390718081843,14056081036875510449,12914981438888303669,3320194923389628691]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_55 : List (List Nat) := [[w105,w5,w3,w1,w11,w38],[w5,w3,w1,w299,w11,w38],[w5,w3,w1,w11,w449,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_55 : LevelN true s15_T 7 s15_d_7_55 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 200 [15227201481351578419,3459836550579565370,14072341679692762915,1419672989851200676,1288085637243601667,12898591991896543233,17850509046583081915,16032643602792286253,3680482893579268418,12924120597549265718,1383514466464510257,2382750802731131318,1529908518399777542,1360104810411466256,103023062733112032,3314963798435364869,131073]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_56 : List (List Nat) := [[w282,w5,w3,w1,w11,w38],[w171,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w143,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_56 : LevelN true s15_T 7 s15_d_7_56 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 222 [2459002924662145570,2451051464607081763,13820124835695559442,3594191025505373690,2450293561810100272,12682157313051730459,9430438093589176388,2356981577947819514,13016426773051777504,16077247014127738372,18059639015103770433,5405650086971182109,12731676903749235424,10642544723135937191,1418944604859311033,901528698169791417,12770960852460964099,12762500815849412947,10642023610867497363,382865549729044795]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_57 : List (List Nat) := [[w5,w3,w1,w11,w143,w52],[w247,w5,w3,w1,w11,w143],[w283,w5,w3,w1,w11,w38],[w5,w3,w1,w115,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_57 : LevelN true s15_T 7 s15_d_7_57 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 268 [8902679360330543035,13094936698077181882,6596834035406248613,12746793619161832379,4151899801772942267,13081966387919633243,8744598751185426843,6177695938263348665,1419499959473247129,4268038176191525691,13238544305533975419,8901285159812929735,12804042461650929787,10122782175747849745,4746625898321221557,2163218189742655422,6206155862784869707,14172833205122923403,792646159682154344,12683465542722329995,3250176509296132,7473949543598964918,2157874561935257611,2167324343948966677,2458998519871185376,2441300802185535968,600342477807678]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_58 : List (List Nat) := [[w257,w5,w3,w1,w11,w38],[w105,w5,w207,w3,w1,w11,w38],[w105,w81,w5,w3,w1,w11,w38],[w81,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_58 : LevelN true s15_T 7 s15_d_7_58 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 239 [16162062268236840960,50630655040573473,137111314859229696,8579409929556832542,4198513944309925655,3311051941721870842,16075930867390930936,230696481088746130,1153286734210091786,4193751146964273921,14067325436587881290,17525075012685263666,11542226905358887213,93490502951515312,17553125014193352976,635186646038558509,11037751571456011315,17339607530189574623,5335159879048935725,2160088048849181235,3178972522630478488,10174409519522389498,14741089914640283859,12321000491895565810,252]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_59 : List (List Nat) := [[w105,w5,w3,w1,w113,w11,w38],[w5,w3,w1,w113,w11,w38],[w105,w5,w3,w1,w11,w82,w38],[w105,w5,w3,w1,w82,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_59 : LevelN true s15_T 7 s15_d_7_59 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 267 [14072726511226401475,3745075136544322388,4014874517845353183,2674568812794863839,3689700297635017530,3551933899369689995,4192275961083034491,4810778846865695455,10028577515851383263,5490841465935552300,4013687161759159859,14288852032154729339,17774947254503099492,14006329178847341101,11736252356701652564,17579851669483171320,248798787995388205,9071670455369731,11532490352158166787,16154417854305665792,3310159619782869777,121613282627833050,3500105271366844681,4580969229268999987,791279775725363,12655923346838323251,11141906246370873823,6281940938847880105,16068873354600374323,2535137624568498]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_60 : List (List Nat) := [[w5,w3,w1,w11,w82,w38],[w5,w3,w1,w82,w38],[w105,w5,w3,w1,w68,w11,w38],[w105,w5,w3,w1,w68,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_60 : LevelN true s15_T 7 s15_d_7_60 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 228 [2157257695953620464,4264328558885920968,3313488317461381856,521857003475173479,105578426509100846,562957201185566,4314693636747100235,12889149653066522103,17564565330308493316,7723092831737970989,8072424170235752448,3466366200990871031,16083258698707866335,16069725484945780898,3312978836872772258,3473174413069390219,3310444806454259984,3680508190087269531,3644220459469307921,3576666512398933811,3692101371973286963,16114939181426402059,1842284177641285201,4380645575991957219,48339217]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_61 : List (List Nat) := [[w5,w3,w1,w68,w11,w38],[w5,w3,w1,w68,w38],[w105,w5,w3,w1,w11,w90,w38],[w105,w240,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_61 : LevelN true s15_T 7 s15_d_7_61 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 230 [4376371915145359363,2158036602460455458,3472804327215460921,2464044238910792224,16308355783233504003,16293480446677429746,12903413343645213203,17455050489568440496,5484805048512744493,3508933239535899359,1313973767131826994,9538362404644307679,2162385762912906744,16154481900858815199,7998494290584808947,3310674179006848769,5476378569020211319,3499314509928992768,17447280544101621538,2694930614487844949,1878003385489007327,11474626505661268703,5476676222115844275,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_62 : List (List Nat) := [[w105,w5,w3,w1,w11,w38,w52],[w105,w5,w3,w1,w11,w38,w88],[w105,w121,w5,w3,w1,w11,w38],[w392,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_62 : LevelN true s15_T 7 s15_d_7_62 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 270 [10834022390679316617,3310595955425251669,3904726796120340796,1272717950350677323,1966824199069711249,72404563265665819,10998599050006796603,4468172263515086887,1153203055015010561,1157426311419933408,2163048657298919904,8762366572769159458,4186676404924035218,1246390649638374145,1153220576360376832,13077121473762865152,3140410555066232306,4878589378544140821,15183806655409179409,4268023840335442608,5425431473256680209,1157771704085254203,0]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_63 : List (List Nat) := [[w5,w3,w1,w302,w11,w38],[w5,w3,w1,w11,w450,w38],[w5,w116,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_63 : LevelN true s15_T 7 s15_d_7_63 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 181 [13798860463822012491,1153281840810057959,5404402017476260785,2163047320459194373,148921925170699777,85941905741914398,3314981382583168513,5971800456930795028,1288048284196163584,144715521961497312,5899506733355753506,2315450409212061627,2323335286268174370,80504188427231266,3170190361058]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_64 : List (List Nat) := [[w279,w5,w3,w1,w11,w52],[w51,w5,w3,w1,w11,w90,w38],[w51,w5,w3,w1,w11,w38],[w5,w351,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_64 : LevelN true s15_T 7 s15_d_7_64 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 245 [1420071708348482481,15941400261775398203,10055266364389284795,13559759427755028623,12780014370248559499,12779874019184416181,7295274705683878373,79687191259075154,593914063673493088,121627426627979008,15865603007690497822,360968946396345731,18171460184429408901,17776019583282500319,13288863252579090505,1359923721971179014,68730403139815564,9801735902080824031,13166305593867663360,217349272442175921,1359948213458488094,9095297629282445,4468415268200140885,3315597106158185987,31465163]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_65 : List (List Nat) := [[w240,w5,w3,w11,w90,w38],[w5,w3,w11,w90,w38,w52],[w5,w3,w1,w11,w38,w401],[w258,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_65 : LevelN true s15_T 7 s15_d_7_65 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 217 [2440988523739633122,16150506544609484830,13093546442879030613,2102602345096091317,1950540987924945766,6564941034929967839,13092346086924168689,6176233696326783413,15194900342788264277,12805442042840424804,5841756110303486225,1842286739703586901,1184411804858396144,1359964059973255574,3580889714617783466,5787162153502579545,8699399773388537889,1360239950075858945,1952680944104116368,4097]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_66 : List (List Nat) := [[w377,w5,w3,w1,w11,w38],[w5,w352,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w260]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_66 : LevelN true s15_T 7 s15_d_7_66 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 236 [8607930781734760994,16100673371897144704,8685204554508629714,8653306122150750328,17343827455763772039,2415920102447877165,14428939211714849,11318108997270815499,2028814274007775,12912758229838267685,216771137364898608,14344527904912912946,2196080596541899290,2442993277614498066,16221986817550717457,2383829260647731489,2458988624081920530]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_67 : List (List Nat) := [[w402,w5,w3,w1,w11,w38],[w137,w5,w3,w1,w11,w38,w52],[w137,w5,w3,w1,w11,w38],[w142,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_67 : LevelN true s15_T 7 s15_d_7_67 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 249 [135808575063867938,2428048035258950219,2172818019596677422,4477107024209277409,12302611110149628385,6170238739933707093,10213999484615242117,12125087292675626681,15195051259829404383,12293886524120706554,15195051465987838687,11812147935273003149,11257773678302932464,2174658773903078785,13008744647561093792,9707627223162841990,9817598674074118251,2679068120433735352,11289007863960462047,14603425130381805240,16097604693030300265,12143573964897591009,16347938651801928950,7388584781231814243,7939272635582483350,136]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_68 : List (List Nat) := [[w5,w71,w3,w1,w11,w38,w52],[w5,w71,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w52,w400],[w311,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_68 : LevelN true s15_T 7 s15_d_7_68 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 241 [1005269771251320735,3310940528368934398,4275713558418763165,12806923826786431313,3311081270490676147,7763002789558074198,15263508082273608415,11398031144852117437,18222373050202645215,3690620450131402285,17356624698668146484,16105399465549855536,1359856177910521330,2545434543781724127,231149581698794243,17573966234580671795,13679611127261284397,16073116172103957975,7541953408843895282,434190742151977880,15577374857835013819,7595726908063528377,16097797367706904237,16075144715216229794,7685790814827013106,17500825107323140518,17500860135740190052,452836849253]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_69 : List (List Nat) := [[w262,w5,w3,w1,w11,w38,w52],[w5,w3,w1,w11,w38,w52,w88],[w5,w3,w1,w11,w52,w88],[w121,w5,w3,w1,w11,w38,w52]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_69 : LevelN true s15_T 7 s15_d_7_69 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 268 [5853367145154447547,12778219932749600625,17662545699175087579,5633423531541728525,13516910392399062541,5705487586069034425,17848698667150302043,8863277629488968973,9343168336561809275,10450885453415026969,6779435955718274585,1265811700653822523,13375446891987232021,16075324120604583349,9879377651334230161,17391594534849968153,1995542760464686637,2382784158551318107,4268030752036811487,1952899854369378641,8205933528007922097,11649216922247365970,649066861340236313,1986122762395161057,145]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_70 : List (List Nat) := [[w99,w5,w3,w1,w11,w52],[w5,w3,w1,w200,w11,w38,w52],[w5,w3,w1,w200,w11,w38],[w5,w3,w1,w11,w38,w52,w401]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_70 : LevelN true s15_T 7 s15_d_7_70 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 249 [13491442064523625393,1420060010324030175,8056160434965795761,14897757444373853621,10055338598055238422,1564819544363199581,6596466882868310751,15398393930954433969,17373465554293497340,16130993562549226269,16076710337560036834,17346707837598766418,1519185405135249197,6146875959373127446,1797744465500418325,824460078780118545,3310781391961904926,13195003865918071519,2355912784503533744,2676178570683998498,2690023496240778542,12292137448735113765,928550057683757670,1610999723004714758,130373449166700054,9311830168659718]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_71 : List (List Nat) := [[w402,w5,w3,w1,w11,w38,w52],[w303,w5,w3,w1,w11,w38,w52],[w303,w5,w3,w1,w11,w38],[w89,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_71 : LevelN true s15_T 7 s15_d_7_71 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 252 [17374872930148786561,2166713079937564733,16076063319498819095,1310008859996614114,16107253887037038866,6150580350997984003,6580798486635155771,8183567296227250517,7939272051198466909,16347885622925326173,7327837862113763086,1565415777523646828,30518183219040352,12706590033913577536,2162296291164749827,1288074701992392556,1641305886523726619,12925399036135059936,12877342930360327938,1301569990701711590,17777207124925121461,9707627230460819651,4256948636842309649,4256212926029589377,3319684750101909819]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_72 : List (List Nat) := [[w5,w276,w3,w1,w11,w38],[w5,w3,w1,w11,w451,w38],[w5,w3,w452,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_72 : LevelN true s15_T 7 s15_d_7_72 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 177 [17429849200928178995,1951398680338837261,12480915139123155227,256773280619516723,2175295054283665971,12760073327401055061,8205609183223026881,135462993954607134,351567743553702398,16191850234390642974,1103653634562073121,2315450409238520437,1300166070464377379,2674616057229103646,16222565856755966466,85537]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_73 : List (List Nat) := [[w247,w5,w3,w1,w11,w88],[w49,w5,w3,w1,w11,w38],[w287,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_73 : LevelN true s15_T 7 s15_d_7_73 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 210 [15272006645109061601,1257033291971968877,6188354773699334529,12947917038853952785,4463830138025413378,12836714674171142080,1457833327881886466,1005059948599543537,1957696034795412559,16072181661768028450,2357725522846331698,1953191401672966879,3547468375158110994,807606829981119539,14925808775215600435,17513091795325754882,2616836630186509581,153175375335854592,1297072989504942595,539048763]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_74 : List (List Nat) := [[w5,w3,w1,w11,w35,w38],[w5,w3,w11,w35,w38],[w121,w5,w3,w1,w11,w38],[w5,w3,w1,w48,w11,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_74 : LevelN true s15_T 7 s15_d_7_74 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 220 [3816463674230488895,4463761215153642998,5606910499179716576,3311847138070344625,16079985019201828675,50489999170072962,16292741104012604337,8225088188635656466,6031792221124194597,12853007188946939649,16078200250319184305,12831797337193837331,16080152987127066096,12948142915945805075,2815839460894290451,2460128822574126001,2428093524378526235,1128046156495856930,49664807647961717,4477107024086176226,6784075108603862529,424025825800757728,607015764419102]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_75 : List (List Nat) := [[w266,w5,w3,w1,w11,w38],[w5,w288,w3,w1,w11,w38],[w267,w5,w3,w1,w11,w38],[w121,w5,w3,w1,w11,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_75 : LevelN true s15_T 7 s15_d_7_75 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 198 [4463437977099636736,1446238084668658065,16113892247966323217,8422045769797367536,4521272886373872,8205632051714524129,135422481193104063,157065257552971038,135440057942278147,1288083855923810590,1230913239677730819,8531907867136881938,446664918472462337,73712487903592750,2442954329794181090,2171262915458375710,139744]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_76 : List (List Nat) := [[w269,w5,w3,w1,w11,w38],[w5,w289,w3,w1,w11,w38],[w5,w3,w1,w94,w11,w38],[w5,w3,w1,w11,w38,w88]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_76 : LevelN true s15_T 7 s15_d_7_76 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 289 [5887225107179483682,730245162061610490,8016699925529239579,2496078677334952874,1004614573305766330,795765730365606741,2425771256921041426,14428939211714849,9664148103888761611,2385530191748681951,2162331672881877794,12695703553511207714,145013146319323680,13591584408337494304,12771629888292769968,12804058587272951366,50489999609980689,2838079280803555186,2699171446012360210,1328884122976806162,2166794375582391815,11385662953442435088,5764695557365899266,600530952987152]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_77 : List (List Nat) := [[w121,w99,w5,w3,w1,w11],[w102,w5,w3,w1,w11,w38],[w5,w150,w1,w11,w38],[w5,w63,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_77 : LevelN true s15_T 7 s15_d_7_77 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 211 [279917941565026338,16149382590321787582,2162784717831691809,1432093270522295083,1302068201094782462,3098737063801602994,12759012210963721079,17293966802433414067,265733830822901037,12770802352469905409,8254882575294679811,337852520043974657,16085469186054881582,16154412968175712754,2158490224104058946,2162074421003578550,274438110966906885,844437815165470,216176100024229379,2061914845502]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_d_7_78 : List (List Nat) := [[w5,w63,w1,w11,w38],[w5,w3,w1,w147,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7_78 : LevelN true s15_T 7 s15_d_7_78 := levelStep_fast (nl := 712) (nx := s15_x_6) (decHints s15_P 117 [14275843616246870019,217038869534605676,236489489364737792,72360731505328387,7052468201796406687,1475317965030651597,3964863948938481920,1550046414772385280,12948149224232321968,13059050584584556819,16851283]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_d_7 : List (List Nat) := ((((((s15_d_7_0 ++ s15_d_7_1) ++ (s15_d_7_2 ++ s15_d_7_3)) ++ ((s15_d_7_4 ++ s15_d_7_5) ++ (s15_d_7_6 ++ (s15_d_7_7 ++ s15_d_7_8)))) ++ (((s15_d_7_9 ++ s15_d_7_10) ++ (s15_d_7_11 ++ (s15_d_7_12 ++ s15_d_7_13))) ++ ((s15_d_7_14 ++ s15_d_7_15) ++ (s15_d_7_16 ++ (s15_d_7_17 ++ s15_d_7_18))))) ++ ((((s15_d_7_19 ++ s15_d_7_20) ++ (s15_d_7_21 ++ (s15_d_7_22 ++ s15_d_7_23))) ++ ((s15_d_7_24 ++ s15_d_7_25) ++ (s15_d_7_26 ++ (s15_d_7_27 ++ s15_d_7_28)))) ++ (((s15_d_7_29 ++ s15_d_7_30) ++ (s15_d_7_31 ++ (s15_d_7_32 ++ s15_d_7_33))) ++ ((s15_d_7_34 ++ s15_d_7_35) ++ (s15_d_7_36 ++ (s15_d_7_37 ++ s15_d_7_38)))))) ++ (((((s15_d_7_39 ++ s15_d_7_40) ++ (s15_d_7_41 ++ (s15_d_7_42 ++ s15_d_7_43))) ++ ((s15_d_7_44 ++ s15_d_7_45) ++ (s15_d_7_46 ++ (s15_d_7_47 ++ s15_d_7_48)))) ++ (((s15_d_7_49 ++ s15_d_7_50) ++ (s15_d_7_51 ++ (s15_d_7_52 ++ s15_d_7_53))) ++ ((s15_d_7_54 ++ s15_d_7_55) ++ (s15_d_7_56 ++ (s15_d_7_57 ++ s15_d_7_58))))) ++ ((((s15_d_7_59 ++ s15_d_7_60) ++ (s15_d_7_61 ++ (s15_d_7_62 ++ s15_d_7_63))) ++ ((s15_d_7_64 ++ s15_d_7_65) ++ (s15_d_7_66 ++ (s15_d_7_67 ++ s15_d_7_68)))) ++ (((s15_d_7_69 ++ s15_d_7_70) ++ (s15_d_7_71 ++ (s15_d_7_72 ++ s15_d_7_73))) ++ ((s15_d_7_74 ++ s15_d_7_75) ++ (s15_d_7_76 ++ (s15_d_7_77 ++ s15_d_7_78)))))))
set_option maxRecDepth 16384 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_0 s15_l_7_1) (LevelN_append s15_l_7_2 s15_l_7_3)) (LevelN_append (LevelN_append s15_l_7_4 s15_l_7_5) (LevelN_append s15_l_7_6 (LevelN_append s15_l_7_7 s15_l_7_8)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_9 s15_l_7_10) (LevelN_append s15_l_7_11 (LevelN_append s15_l_7_12 s15_l_7_13))) (LevelN_append (LevelN_append s15_l_7_14 s15_l_7_15) (LevelN_append s15_l_7_16 (LevelN_append s15_l_7_17 s15_l_7_18))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_19 s15_l_7_20) (LevelN_append s15_l_7_21 (LevelN_append s15_l_7_22 s15_l_7_23))) (LevelN_append (LevelN_append s15_l_7_24 s15_l_7_25) (LevelN_append s15_l_7_26 (LevelN_append s15_l_7_27 s15_l_7_28)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_29 s15_l_7_30) (LevelN_append s15_l_7_31 (LevelN_append s15_l_7_32 s15_l_7_33))) (LevelN_append (LevelN_append s15_l_7_34 s15_l_7_35) (LevelN_append s15_l_7_36 (LevelN_append s15_l_7_37 s15_l_7_38)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_39 s15_l_7_40) (LevelN_append s15_l_7_41 (LevelN_append s15_l_7_42 s15_l_7_43))) (LevelN_append (LevelN_append s15_l_7_44 s15_l_7_45) (LevelN_append s15_l_7_46 (LevelN_append s15_l_7_47 s15_l_7_48)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_49 s15_l_7_50) (LevelN_append s15_l_7_51 (LevelN_append s15_l_7_52 s15_l_7_53))) (LevelN_append (LevelN_append s15_l_7_54 s15_l_7_55) (LevelN_append s15_l_7_56 (LevelN_append s15_l_7_57 s15_l_7_58))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s15_l_7_59 s15_l_7_60) (LevelN_append s15_l_7_61 (LevelN_append s15_l_7_62 s15_l_7_63))) (LevelN_append (LevelN_append s15_l_7_64 s15_l_7_65) (LevelN_append s15_l_7_66 (LevelN_append s15_l_7_67 s15_l_7_68)))) (LevelN_append (LevelN_append (LevelN_append s15_l_7_69 s15_l_7_70) (LevelN_append s15_l_7_71 (LevelN_append s15_l_7_72 s15_l_7_73))) (LevelN_append (LevelN_append s15_l_7_74 s15_l_7_75) (LevelN_append s15_l_7_76 (LevelN_append s15_l_7_77 s15_l_7_78)))))))
def s15_x_7 := toC16 s15_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_7 : 319 = s15_d_7.length := by decide +kernel
def s15_d_8_0 : List (List Nat) := [[w2,w5,w3,w1,w11,w38],[w5,w3,w6,w1,w11,w38],[w112,w5,w3,w1,w11,w38],[w4,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_0 : LevelN true s15_T 8 s15_d_8_0 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 270 [3895333255842631243,17519274198247521469,2261356439416348544,1029991961907171127,4832165653197929540,5419162699037624847,12919581530597405628,14848293529489486068,3441308440117158651,4632872379085726971,5405643687015481486,7729308634169258720,12988646240008925264,13261694094862664707,3407900009361533830,5425435189588280320,958990402918042373,5421009362058431307,812535224423694411,483209053545362432,5408347084070105163,12731676906298324144,4614783000150536951,16452850566205288238,5544545898325808113,5421845442930734148,3797461600521894372,13288863252122743627,2409124234986998]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_1 : List (List Nat) := [[w5,w3,w1,w24,w11,w38],[w9,w5,w3,w1,w11,w38],[w18,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w32,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_1 : LevelN true s15_T 8 s15_d_8_1 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 259 [2185904081789145572,6864808424978553076,17406658150062340339,16520706737849970540,10439095744568095813,16088058210398309880,10332937391873215120,9563029564312737117,17777599395881370987,6875707469561510120,6144411028779907976,2185489670600345269,18185398936010094943,6194969455911059340,2445910937926886901,5414646985624055919,12744970401615093515,17382527054107860772,4662581259302007452,8007949477812286571,17345249524191597600,17441115280050461453,13159354428428431705,8786841094323250870,4627999352193885938,4629852097472039038,6084371943388198064,3387191166720299072,8017537308283640644,1027]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_2 : List (List Nat) := [[w12,w5,w3,w1,w11,w38],[w33,w5,w3,w1,w11,w38],[w246,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w167]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_2 : LevelN true s15_T 8 s15_d_8_2 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 266 [5406587864375292447,10305765870770521264,17351509218410366334,7730217667289357235,2000711232384868852,8570350533006906356,483871148740210432,7998869816816924336,5423532712171008441,2652866170281274831,4910171824412846917,16439796957983396063,804010230653699058,1334950166163821067,2062432279251261547,10164047891439237947,1529881480486927185,4921764874724110651,4703645233784506895,16858860445899179035,4268023879979938591,4819198201139239697,18228437601317305278,1005354326996941679,4963212271235948334,7740345717574093614,4281592030268142520,17502205260798033823,20568116749]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_3 : List (List Nat) := [[w178,w5,w3,w1,w11,w38],[w453,w5,w3,w1,w11,w38],[w5,w3,w1,w26,w11,w38],[w27,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_3 : LevelN true s15_T 8 s15_d_8_3 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 247 [16203882163754438203,18221809608745153722,16203931728021806605,17356686838777974271,16086591731065100017,8002322527801308400,7730063803932668996,4878441643806232052,7713249925737954078,12626768390739653039,16642691437040462581,2158266243675709243,16090040146384248608,6925961190352765953,6133417815894082644,16077367638365172196,1145105371457518081,1232608714711335856,13165060852825537339,2185565253392218899,12991560030833729355,13254339357930729472,12703280171714289238,5407326742468318468,5405362665929317872,49552012903309131,5769638318141062099,2386335779152808734,8879748341659534579,5425487040144685999,7739144287079571027,6103878788204376863,16522357602604331861,1058305216265395701]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_4 : List (List Nat) := [[w5,w125,w3,w1,w11,w38],[w5,w3,w1,w11,w50,w38],[w103,w5,w3,w1,w11,w38],[w39,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_4 : LevelN true s15_T 8 s15_d_8_4 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 311 [14684054544977618,1297085867369233587,15068466349386432463,12849041259907379282,572785213516227764,5696964790307533744,144606879136566050,144709698017282848,17374734206814920523,12733768518444562341,8006068305422981108,17631597696376318715,5404570998668570874,12705976709132120176,123629049509885188,49605500911555039,2440752308614902911,17344492512365005580,16101780780701766173,12703329660659765025,4254603055965532339,6871638978446004979,17357118271127554939,337810585314073402,8574977042816294731,12826445300502835679,5425436220379514036,5414816913123396434,4257223775991047247,9507539577876447307,14335283546109375099,5405641185958761647,5713743020505822384,9795721655132029445,2338669944840571]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_5 : List (List Nat) := [[w5,w426,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w143],[w105,w5,w3,w1,w11,w38],[w279,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_5 : LevelN true s15_T 8 s15_d_8_5 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 297 [5419015347082867635,1953960115757241163,4143095264837308699,1419570338826286005,13020324273715167711,5425451389825534772,12759174594344235835,13019918683041829811,12682338555053406132,17632636730082194352,12703322716770411549,12948100373256335364,12682335238820136116,14408061648816829360,13133023502951712075,337852472989059843,13903539590640714207,12963608775440810463,15082338271716783027,17590495278447194970,16096695290197725663,2158440140528022097,3407900701975530325,18032322284017921342,17573291193297420220,5412186881548041066,15254224873339548851,14696296440962293242,12699016224449444781,5407505797070472372,381481059219099723,2184772505491468363,17816094212958665547,5409865150461213653,4255421181436232880,12771070677330497537,4115]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_6 : List (List Nat) := [[w5,w3,w1,w11,w90,w38],[w240,w5,w3,w1,w11,w38],[w5,w3,w1,w11,w38,w52],[w247,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_6 : LevelN true s15_T 8 s15_d_8_6 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 271 [12684000353187794447,13731198250256834038,8534098665216838,12692865517693698895,7286243772168425220,13786953276179037776,17310459286792126047,8498920345399401228,13256049142334440007,16508214390503721764,12765719870343035681,8584394612654449395,2879807754668567314,17678066419651464999,3417020391491953944,17778750488328427199,12754721272143506419,5097056491737577139,16077380540545458655,4289664565617620001,17662541305612860031,12714189471201780191,5415329999187549684,4268098785606877013,13074476689771426271,9736210037896322547,2952797708504101343,4257403336438542815,12948366927309575227,4277981899634971827,16074387169932819221,7711278274828390529,4281580815401030117,17559835876972712881,1537200055414504391,253689863665]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8_7 : List (List Nat) := [[w5,w3,w1,w48,w11,w38],[w5,w3,w1,w11,w38,w88],[w121,w5,w3,w1,w11,w38],[w99,w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_8_7 : LevelN true s15_T 8 s15_d_8_7 := levelStep_fast (nl := 319) (nx := s15_x_7) (decHints s15_P 309 [18198990044624108335,9358263712662867429,15076709126503080994,12948889115832479932,13766137033852318644,13051778320076578995,6031870071704919539,12948167450750035259,1419673368289063443,11886038709121286623,11463901821180985088,2314286842198290439,8366350019325976337,16069007229287713520,5823438518946177,16075395588886224657,9358221643916579201,4251907206804528922,17446090094180283312,17494265676467280662,15572867745393085191,5886925092836809554,2303624133798507442,11485855869819728061,3071203274321449200,17344786114197575409,17865974475740285914,5833694095223757601,4253964244438039329,113116911235216304,337815180688994363,4273996439363903291,16085456246035288543,9867402310869262209,12948148002054199543,17295088107232626451,16085469186053833092,17382491246501803633,3868957]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
def s15_d_8 : List (List Nat) := (((s15_d_8_0 ++ s15_d_8_1) ++ (s15_d_8_2 ++ s15_d_8_3)) ++ ((s15_d_8_4 ++ s15_d_8_5) ++ (s15_d_8_6 ++ s15_d_8_7)))
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := (LevelN_append (LevelN_append (LevelN_append s15_l_8_0 s15_l_8_1) (LevelN_append s15_l_8_2 s15_l_8_3)) (LevelN_append (LevelN_append s15_l_8_4 s15_l_8_5) (LevelN_append s15_l_8_6 s15_l_8_7)))
def s15_x_8 := toC16 s15_d_8
theorem s15_n_8 : 32 = s15_d_8.length := rfl
def s15_d_9 : List (List Nat) := [[w5,w3,w1,w11,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_9 : LevelN true s15_T 9 s15_d_9 := levelStep_fast (nl := 32) (nx := s15_x_8) (decHints s15_P 40 [1112659509393813519,2261358002516266834,1094644987300135159,2283598993516146522,17708705354552959226,17437409793854993842,12779279]) s15_cfg s15_l_8 s15_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 10 := lowSearch s15_B s15_l_9 (by decide +kernel)

def stop_T : Nat := 374378465102268970
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,5,13),(4,4,20),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (217020518514230019,7,[4,5,3,0],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,10,[3,5,2,4,0],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
def stop_Z : List SliceD := [(217020518514230019,7,[4,5,3,0],false),(3689348814741910323,10,[3,5,2,4,0],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,3,5,9,17,20,23,24,26,33,35,36,40,49,53],[0,2,4,7,8,13,16,18,32,38,44,51,55])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,512,131072,1048576,8388608,16777216,67108864,8589934592,34359738368,68719476736,1099511627776,562949953421312,9007199254740992]
def stop_QM : List Nat := [1,4,16,128,256,8192,65536,262144,4294967296,274877906944,17592186044416,2251799813685248,36028797018963968]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w5,w3,w1,w11,w38,w454]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 38 [12976299060563969,1157442765409226753,46708822032]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18072365608607282645
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.not, [13]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [15, 2]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 7) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127498__k13

theorem PEqualNP.Outside.V_meta_127498__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072365608607282645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18072365608607282645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127498__k13.upper, PEqualNP.Outside.V_meta_127498__k13.lower⟩
