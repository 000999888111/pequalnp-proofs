import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128063__k13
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
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Unit
def mkKwM (_ : KwD) : KwM := ()
def kwOK (_ : Nat) (_ : KwD) : Bool := false
def kwFast (_ : List Nat) (_ : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (_nd : (l.map W).Nodup) (_size : l.length = k + 1) (_lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (_h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases hT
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

def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)

theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

theorem tooSmall_zero_not {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


def y0:=0xf0f0f0f0f0f0f0f0
def y1:=0xaaaaaaaaaaaaaaaa
def y2:=0xffff0000ffff0000
def y3:=0xff00ff00ff00ff00
def y4:=0xcccccccccccccccc
def y5:=0xffffffff00000000
def y6:=0xfcfcfcfcfcfcfcfc
def y7:=0xffaaffaaffaaffaa
def y8:=0xf000f000f000f0
def y9:=0xffffff00ffffff00
def ya:=0xa0a0a0a0a0a0a0a0
def yb:=0xfffff0f0fffff0f0
def yc:=0xa0a0a0a0a0a0a0a
def yd:=0xff0aff0aff0aff0a
def ye:=0xfff0fff0fff0fff0
def yf:=0xc0c0c0c0c0c0c0c
def yg:=0xfafafafafafafafa
def yh:=0xffffffffff00ff00
def yi:=0x5050505050505050
def yj:=0xf0f00000f0f0
def yk:=0x5555555555005500
def yl:=0xffffffffaaaaaaaa
def ym:=0xf0f00000f0f0000
def yn:=0x5555555500000000
def yo:=0xffffccccffffcccc
def yp:=0xf0f0f000f0f0f000
def yq:=0xff00f000ff00f0
def yr:=0xf0f00000f0f00000
def yt:=0xf0a0f0a0f0a0f0a
def yu:=0xffffffffffaaffaa
def yv:=0xaa00aa00aa00aa
def yw:=0xccfcccfcccfcccfc
def yx:=0xfc00fc00fc00fc
def yy:=0xff000000ff0000
def yz:=0xf0a0f0a0f0a0f0a0
def yA:=0x5454545454545454
def yB:=0x3333000033330000
def yC:=0xccccfcfcccccfcfc
def yD:=0xff00ff00000000
def yE:=0xffffaaaaffffaaaa
def yF:=0xeeeeeeeeeeeeeeee
def yG:=0xf0f0f000f0f0f00
def yH:=0x55005500000000
def yI:=0xfcfcfcfc00000000
def yJ:=0xff55ff55ff00ff00
def yK:=0xffff00f0ffff00f0
def yL:=0x3030303030303030
def yM:=0xfff0ff00fff0ff00
def yN:=4244438268
def yO:=0x5555550055555500
def yP:=0xfcfcccccfcfccccc
def yQ:=0xf0f0a0a0f0f0a0a
def yR:=0xff00ff00aa00aa
def yS:=0xf0f0c0c0f0f0c0c
def yT:=0xffaaff00ffaaff00
def yU:=0xfcfcfcfcfca8fca8
def yV:=0xaa0aaa0aaa0aaa0a
def yW:=0xffa0ffa0ffa0ffa0
def yX:=0xaafaaafaaafaaafa
def yY:=0xffccffccffccffcc
def yZ:=0xa8a8a8a8a8a8a8a8
def y00:=0xfff00000fff0
def y01:=0xff0fff00ff0fff00
def y02:=0xf0f0a0a0f0f0a0a0
def y03:=0x2222222222222222
def y04:=0xfcfcfcfca8a8a8a8
def y05:=0xff50ff50ff50ff50
def y06:=0xfffffff0fffffff0
def y07:=0xfffcfffcff00ff00
def y08:=0xaaffaaffaaaaaaaa
def y09:=0xc0c0c0c0c0c0c0c0
def y0a:=0x5555000055550000
def y0b:=0xff00fff0ff00fff0
def y0c:=0x5f5f5f5f5f0a5f0a
def y0d:=0xfefefefeaaaaaaaa
def y0e:=0xfca8fca8fca8fca8
def y0f:=0xffaaff0affaaff0a
def y0g:=0xffaa0000ffaa
def y0h:=0xf5f5f0f0f5f5f0f0
def y0i:=0xaaaa0000aaaa
def y0j:=0xf000f000f000f000
def y0k:=0xf5f5f500f5f5f500
def y0l:=0xff00cc00ff00cc
def y0m:=0xaaaaaa00aaaaaa00
def y0n:=0xf050f050f050f050
def y0o:=0x5555505055555050
def y0p:=0x5550555055505550
def y0q:=0xecececececececec
def y0r:=0xffeeccccffeecccc
def y0s:=0xffffffffff0aff0a
def y0t:=0xf5f5f5f5f500f500
def y0u:=0xffaa0000ffaa0000
def y0v:=0xf5f5f5f5f5f0f5f0
def y0w:=0xf0ff0f00f0ff0f0
def y0x:=0xfffafffafffafffa
def y0y:=0xfa00fa00fa00fa
def y0z:=0xaaaa0000aaaa0000
def y0A:=0xa0a0f0f0a0a0f0f0
def y0B:=0xdcdcdcdcdcdcdcdc
def y0C:=0xfafa0000fafa
def y0D:=0x5f0a5f0a5f0a5f0a
def y0E:=0x5554555455005500
def y0F:=0xafafa0a0afafa0a0
def y0G:=0xafafaf00afafaf00
def y0H:=0xff33ff00ff33ff00
def y0I:=0x5c5c5c5c5c5c5c5c
def y0J:=0xf0f05050f0f05050
def y0K:=0xd0d0d0d0d0d0d0d0
def y0L:=0xaa00aa00aa00aa00
def y0M:=0xfffaf0f0fffaf0f0
def y0N:=0xfc00fc00a800a8
def y0O:=0xa0a0a0a0a0f0a0f0
def y0P:=0x5f5f5f005f5f5f00
def y0Q:=0x5555f5f50000f0f0
def y0R:=0xff00aa00ff00aa
def y0S:=0xf0f0fafaf0f0fafa
def y0T:=0xaaaa0a0aaaaa0a0a
def y0U:=0xf2f2f2f2f2f2f2f2
def y0V:=0x4444444444444444
def y0W:=0xff0f0000ff0f0000
def y0X:=0xa0f5a0f5a0a0a0a0
def y0Y:=0x5f5f5f5f5f005f00
def y0Z:=0xfcfcfcfcfc00fc00
def y10:=0xaaaa0000aaff0000
def y11:=0xacacacacacacacac
def y12:=0xa0a0a0f0a0a0a0f0
def y13:=0x5555f5f55500f5f0
def y14:=0xf500f500f000f0
def y15:=0xf500f500000000
def y16:=0xcc0ccc0ccc0ccc0c
def y17:=0xfcecfcecfcecfcec
def y18:=0xeeeecccceeeecccc
def y19:=0xff0faa0aff0faa0a
def y1a:=0xf5f5f5f0f5f5f5f0
def y1b:=0xffffffff0000f0f0
def y1c:=0xaaa0aaa0aaa0aaa0
def y1d:=0x8888888888888888
def y1e:=0xff000000ff000000
def y1f:=0xeecceecceecceecc
def y1g:=0xf000f000f000f00
def y1h:=0xf0fff0f0f0fff0f0
def y1i:=0xfffefffeffaaffaa
def y1j:=0xa8a8a8a8a8fca8fc
def y1k:=0xfcfcfcfcfc08fc08
def y1l:=0xffaaff00ffffff00
def y1m:=0xf0e0c0c0f0e0c0c
def y1n:=0xffff5555ffff5500
def y1o:=0xffaaf0a0ffaaf0a0
def y1p:=0xe0e0c0c0e0e0c0c
def y1q:=0xfffcfffcffa8ffa8
def y1r:=0xffa8ffa8ffa8ffa8
def y1s:=0x5f5f50505f5f5050
def y1t:=0xfffa0000fffa
def y1u:=0xfafafa00fafafa00
def y1v:=0xff0a0000ff0a
def y1w:=0xf500f000f500f0
def y1x:=0xffff5050ffff5050
def y1y:=0xf0000000f0
def y1z:=0xfafaf0f0fafaf0f0
def y1A:=0x5050f0f05050f0f0
def y1B:=0xaaaafafaaaaafafa
def y1C:=0xf4f4f4f4f4f4f4f4
def y1D:=0xb0b0b0b0b0b0b0b0
def y1E:=0x8a8a8a8a8a8a8a8a
def y1F:=0xe0e0e0e0e0e0e0e0
def y1G:=0x50f050f050f050f0
def y1H:=0xaaa0aaa0aaa0aaa
def y1I:=0xffaacc88ffaacc88
def y1J:=0xfafa0000fafa0000
def y1K:=0xee00ee00ee00ee
def y1L:=0x3330333033303330
def y1M:=0x5454545454005400
def y1N:=0xfffffc08fffffc08
def y1O:=0xeeeecccceeffcccc
def y1P:=0xfafaf0f0fafff0f0
def y1Q:=0xfafa0a0afafa0a0a
def y1R:=1414812756
def y1S:=0xfc08fc08fc08fc08
def y1T:=0xff0fff0fff0aff0a
def y1U:=0x5500f5000000f0
def y1V:=0x5f5f4c4c5f5f4c4c
def y1W:=0xffffff0affffff0a
def y1X:=0xff0a0000ff0a0000
def y1Y:=0xafaf8c8cafaf8c8c
def y1Z:=0xf0a0ffaaf0a0ffaa
def y20:=0x505050f0505050f0
def y21:=0xf0a0f000f0a0f00
def y22:=0xaeae0c0caeae0c0c
def y23:=0xff0fff0aff0fff0a
def y24:=0xcccc0c0ccccc0c0c
def y25:=0x5555555500005050
def y26:=0xffff0f0f00000000
def y27:=0xe0e0e0e0e0e0e0e
def y28:=0xffffa0a0ffffa0a0
def y29:=0xf3f3f0f0f3f3f0f0
def y2a:=0xffff0a0affff0a0a
def y2b:=0xf0faf0faf0faf0fa
def y2c:=0xff00ffaaff00ffaa
def y2d:=0xfff00000fff00000
def y2e:=0xfffcfffcfffcfffc
def y2f:=0xf0000000f0000
def y2g:=0xcececececececece
def y2h:=0xc4c4c4c4c4c4c4c4
def y2i:=0xa2a2a2a2a2a2a2a2
def y2j:=0xbabababababababa
def y2k:=0xeaeaeaeaeaeaeaea
def y2l:=0x4c4c4c4c4c4c4c4c
def y2m:=0x3232323232323232
def y2n:=0x3300330033003300
def y2o:=0xff000000ff00
def y2p:=0xeee0eee0eee0eee0
def y2q:=0x5f5e5f5e5f0a5f0a
def y2r:=0x5f5f5f505f5f5f50
def y2s:=0xfe00fe00aa00aa
def y2t:=0xfefefefefeaafeaa
def y2u:=0x5050f0f05000f0f0
def y2v:=0xf0f5f000f0f5f000
def y2w:=0xff0eff0cff0eff0c
def y2x:=0x55f0f50000f0f0
def y2y:=0xa0ffa0ffa0a0a0a0
def y2z:=0xfffa0000fffa0000
def y2A:=0xffff0f0affff0f0a
def y2B:=0xf5000000f50000
def y2C:=0xaff0aff0a0a0a0a
def y2D:=0xffaa0f0affaa0f0a
def y2E:=0xf0affaa0f0affaa
def y2F:=0xfffffffff0a0f0a0
def y2G:=0xc4c0c4c0c4c0c4c
def y2H:=0xf5f00000f5f0000
def y2I:=0xffffffff0f0a0f0a
def y2J:=0xf0f5f0f500000000
def y2K:=0x50f0f00050f0f0
def y2L:=0xfff0ff50fff0ff50
def y2M:=0xffff5555ff005500
def y2N:=0x55f500f055f500f0
def y2O:=0xffff0f0faaaa0a0a
def y2P:=0xf000f000a000a0
def y2Q:=0xf000f000a000a
def y2R:=0xfff5fff5fff0fff0
def y2S:=0xa000a000f000f0
def y2T:=0xff55fff5ff00fff0
def y2U:=0xff54ff54ff54ff54
def y2V:=0xffff0f0fff000f00
def y2W:=0xa0f0a0f0a0a0a0a0
def y2X:=0xa0f0a0f0a0a0a0a
def y2Y:=0xccfcccfc00000000
def y2Z:=3439119612
def y30:=0xecececececfcecfc
def y31:=0xff0eff0eff0eff0e
def y32:=0xee0eee0eee0eee0e
def y33:=0xff22ff22ff22ff22
def y34:=0x5555444455554444
def y35:=0xfffffafafffffafa
def y36:=0xffffffaaffffffaa
def y37:=0xf0f0c0c0f0f0c0c0
def y38:=0xffff00aaffff00aa
def y39:=0xfffafff0fffafff0
def y3a:=0xf0a0f000f0a0f000
def y3b:=0xffffffffffaaff00
def y3c:=0xfcfcececfcfcecec
def y3d:=0xff55ff00ff55ff00
def y3e:=0xaaaaa0a0aaaaa0a0
def y3f:=0xff0fcc0cff0fcc0c
def y3g:=0xff0fff0cff0fff0c
def y3h:=0xfcfcfcccfcfcfccc
def y3i:=0x8c8c8c8c8c8c8c8c
def y3j:=0xaeaeaeaeaeaeaeae
def y3k:=0xcc00cc00cc00cc
def y3l:=0xfc00fc00fc00fc00
def y3m:=0xfac8fac8fac8fac8
def y3n:=0xf0cffcc0f0cffcc
def y3o:=0xfff00000fff0000
def y3p:=0xc8c8c8c8c8c8c8c8
def y3q:=0x2a2a2a2a2a2a2a2a
def y3r:=0x2a0a2a0a2a0a2a0a
def y3s:=0xdd00dd00dd00dd00
def y3t:=0xa000a000a000a000
def y3u:=0x5f005f005f005f00
def y3v:=0x44cc44cc44cc44cc
def y3w:=0xcf00cf00cf00cf00
def y3x:=0x88aa88aa88aa88aa
def y3y:=0xc0f0c0f0c0f0c0f0
def y3z:=0xfef0fef0fef0fef0
def y3A:=0xeeeaeeeaeeeaeeea
def y3B:=0xee00ee00ee00ee00
def y3C:=0xccc0ccc0ccc0ccc0
def y3D:=0x3333330033333300
def y3E:=0xff00f000ff00f000
def y3F:=0xa0f0a0f0a0f0a0f0
def y3G:=0x5500550055005500
def y3H:=0x5e5e5e5e5e0a5e0a
def y3I:=0x1313131313021302
def y3J:=0xfff5fff5ff00ff00
def y3K:=0xfffefffeff0aff0a
def y3L:=0xff0e0c0cff0e0c0c
def y3M:=0xff0af0f0ff0af0f0
def y3N:=0xffff0f0fff0a0f0a
def y3O:=0xf5f0f50000f0f0
def y3P:=0xff00ff00a800a8
def y3Q:=0xff0eff0eff0aff0a
def y3R:=0xffaaf0f0ffaaf0f0
def y3S:=0xe0e0c0c0e0f0c0c
def y3T:=0x3303330333023302
def y3U:=0xff5cff5cff5cff5c
def y3V:=0xafafafa0afafafa0
def y3W:=0xfffa0f0afffa0f0a
def y3X:=0xf400f400f400f4
def y3Y:=0xffceccccffcecccc
def y3Z:=0xac00ac00ac00ac
def y40:=0xffacffacffacffac
def y41:=0xfffffffffca8fca8
def y42:=0xf5f0c4c0f5f0c4c
def y43:=0xf5f0f5f0f0a0f0a
def y44:=0x55ffff0000ffaa
def y45:=0xcac0cac0cac0cac
def y46:=0xfaf0c8c0faf0c8c
def y47:=0xfcfefcfe00aa00aa
def y48:=0xee0ecc0cee0ecc0c
def y49:=0xffaeff0cffaeff0c
def y4a:=0xfc00fc00fc54fc54
def y4b:=0xccfcccfcccecccec
def y4c:=0xf0f0f050f0f0f000
def y4d:=0xf0f0f050f0f0f00
def y4e:=0x5555fff50000fff0
def y4f:=0x555555f5000000f0
def y4g:=0xffffffffffa8ffa8
def y4h:=0x5757575757005700
def y4i:=0xfcfcfc0cfcfcfc0c
def y4j:=0x54545c5c54545c5c
def y4k:=0xf0f0f0f0a0a0a0a0
def y4l:=0xe0e0e0e0a0a0a0a
def y4m:=0xfffcfffcfff0fff0
def y4n:=0xf500f400f500f4
def y4o:=0xf0f0f300f0f0f300
def y4p:=0xf0f0ccc0f0f0ccc
def y4q:=0xaaafaaa0aaafaaa0
def y4r:=0xffff0000ffff0
def y4s:=0xeefeeefeaaaaaaaa
def y4t:=0xaaaaa0a0aaffa0f0
def y4u:=0x5500f500000000
def y4v:=0xf0f0ff00f0f0ff00
def y4w:=0xffe0ffe0ffe0ffe0
def y4x:=0xe000e000e000e
def y4y:=0xf200f200f200f2
def y4z:=0xffd0ffd0ffd0ffd0
def y4A:=0xffffffffffa0ffa0
def y4B:=0x5f005f00000000
def y4C:=0xfafac8c8fafac8c8
def y4D:=0xa0afafa0a0afafa
def y4E:=0xfefeccccfefecccc
def y4F:=0xffceffceffceffce
def y4G:=0x3302330233023302
def y4H:=0xf5f5c4c4f5f5c4c4
def y4I:=0x54005400540054
def y4J:=0xcf8acf8acf8acf8a
def y4K:=0xfffff0a0fffff0a0
def y4L:=0xf5f0f5f00000000
def y4M:=0xf0f50000f0f50000
def y4N:=0xf0f0f0a0f0f0f0a
def y4O:=0xf0f0fffaf0f0fffa
def y4P:=0xf0f00050f0f00050
def y4Q:=0xf0f000a0f0f000a0
def y4R:=0xf0f000a0f0f000a
def y4S:=0xfc54fc54fc54fc54
def y4T:=0x4040c0c04040c0c
def y4U:=0xfa00f000fa00f0
def y4V:=0x8c8c0c0c8c8c0c0c
def y4W:=0xff50fff0ff50fff0
def y4X:=0x5000f0005000f0
def y4Y:=0x5550fff05550fff0
def y4Z:=0xaafa00f0aafa00f0
def y50:=0x5555ffff5500ff00
def y51:=0xfff0aaa0fff0aaa0
def y52:=0xf000a000f000a
def y53:=0xc0c4c4c0c0c4c4c
def y54:=0xfff0ffa0fff0ffa0
def y55:=0xfff0fffafff0fffa
def y56:=0xf000fa00f000fa
def y57:=0xfcfcdcdcfcfcdcdc
def y58:=0xc0c8c8c0c0c8c8c
def y59:=0xfff05550fff05550
def y5a:=0xf0aafa00f0aafa
def y5b:=0xffaaff0000aaaa
def y5c:=0xfff5fff0fff5fff0
def y5d:=0x4c4c0c0c4c4c0c0c
def y5e:=0xffa0fff0ffa0fff0
def y5f:=0xffffffffa0a0f0f0
def y5g:=0xaaa0fff0aaa0fff0
def y5h:=0xffffff55ffffff00
def y5i:=0xfcfc0c0cfcfc0c0c
def y5j:=0xf5f5f4f4f5f5f4f4
def y5k:=0xfff0ccc0fff0ccc0
def y5l:=0xf000c000f000c
def y5m:=0xfff0ffc0fff0ffc0
def y5n:=0xafafaeaeafafaeae
def y5o:=0xa0a0a2a2a0a0a2a2
def y5p:=0xb0b0a0a0b0b0a0a
def y5q:=0xfffcccccfffccccc
def y5r:=0xfff0ff0000f0f0
def y5s:=0xaa0aaa00aa0aaa00
def y5t:=0x5505550055055500
def y5u:=0xfafafaf0fafafaf0
def y5v:=0xc0c0ccc0c0c0ccc
def y5w:=0xafafafaaafafafaa
def y5x:=0xa0a0a0aaa0a0a0aa
def y5y:=0xa0f0a0a0a0f0a0a
def y5z:=0xff30ff30ff30ff30
def y5A:=0xbbbbaaaabbbbaaaa
def y5B:=0xc0c0f0f0c0c0f0f0
def y5C:=0xa000a000a000a
def y5D:=0xfafaaaaafafaaaaa
def y5E:=0xafafaaaaafafaaaa
def y5F:=0xaaffaaaaaaffaaaa
def y5G:=0xf000f0f0f000f0f0
def s0_T := 0x3e3e3e3e3e3e3e3e
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,2,3]]
def s0_d_1 : List (List Nat) := [[y4,y0U],[y2g,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 2 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[y4,yF,y0],[y03,y4,y0],[y4,y0,yg],[yc,y4,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 2) (nx := s0_x_1) (decHints s0_P 2 [16]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 4 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 4) (nx := s0_x_2) (decHints s0_P 4 [12816]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T := 0x7e7e7e7e7e7e7e7e
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64]
def s1_QM : List Nat := [1,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,5,10,1,2,3,4,6,7,8,9,11,12,13,14]]
def s1_d_2 : List (List Nat) := [[y1d,yF,y0],[y1,y4,y0U],[y1,y4,y0K],[y1,y4,y1C],[y1,y1D,y4],[ya,y4,yg],[y1,y2g,y0],[y1,y2h,y0],[y1,y0B,y0],[y3i,y1,y0],[y1,y09,y6],[y3j,y4,y0],[y2i,y4,y0],[y2j,y4,y0],[y1E,y4,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 15 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[y1d,y1,y4,y0],[y1,y4,yF,y0],[y03,y1,y4,y0],[y0V,y1,y4,y0],[ya,y1,y4,y0],[y1,y4,y0,yg],[yc,y1,y4,y0],[yi,y1,y4,y0],[y1,y09,y4,y0],[y1,y4,y0,y6],[yf,y1,y4,y0],[yL,y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 15) (nx := s1_x_2) (decHints s1_P 18 [0xb22a98711654300,3877659]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
theorem s1_n_3 : 12 = s1_d_3.length := rfl
def s1_d_4 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 12) (nx := s1_x_3) (decHints s1_P 12 [0xb2a987165430]) s1_cfg s1_l_3 s1_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T := 0x2efe2efe2efe2efe
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (43605,5,[0,1,2],false) := mkEqSlice (src := 0) (dst := 3) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(43605,5,[0,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s2_QM : List Nat := [1,256,4096,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_4 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T := 0xa8eca8eca8eca8ec
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s3_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T := 0x2c2c2c2c2c2c2c2c
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32]
def s4_QM : List Nat := [1,2,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 3 5 32 1057 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1 : List (List Nat) := [[y4,y1F],[y0B,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[y4,yF,y0],[y03,y4,y0],[ya,y4,y0],[yi,y4,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [12816]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T := 0x2e2e2e2e2e2e2e2e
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
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T := 0xac80ac80ac80ac8
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [8,64,128,512,2048]
def s6_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 2 2 2047 5 11 2048 17600780175361 0x7fffffffffffff s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,2,1,3]]
def s6_d_3 : List (List Nat) := [[yc,y4,y0,y3],[y3k,y1,y0,y3]]
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 4 [12816]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T := 0x6a6a6a6a6a6a6a6a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64]
def s7_QM : List Nat := [1,4,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4]]
def s7_d_1 : List (List Nat) := [[y1,y09]]
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[y1,y09,y4],[y1,y09,y0],[y1,y09],[yf,y1,y4],[yL,y1,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 2 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 5 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 5) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T := 0xeac8eac8eac8eac8
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s8_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T := 0x2cf02cf02cf02cf0
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s9_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[2,1,3],false) := mkSlice (w := 1) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s9_B s4_B s4_L (by decide +kernel)
def s9_Z : List SliceD := [(21845,4,[1,2,3],false),(43690,4,[2,1,3],false),(65280,4,[0,1,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(0,3,2)]),(1,[]),(0,[]),(0,[(1,0,1)]),(2,[]),(0,[(2,0,1)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s9_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 6 6 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,4,2,6,0,3,5,7,8,9]]
def s9_d_3 : List (List Nat) := [[y1,y4,y0,y3l]]
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [4]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 1 = s9_d_3.length := rfl
def s9_d_4 : List (List Nat) := [[y1,y09,y4,y0,y3],[y1,y4,y0,y6,y3],[yf,y1,y4,y0,y3],[yL,y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 1) (nx := s9_x_3) (decHints s9_P 12 [2619949983008]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 4 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 4) (nx := s9_x_4) (decHints s9_P 17 [0x731e022e020021e0,516504]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T := 0xaf8ffc80af8ffc8
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (2863267840,4,[1,2,3],false) := mkSlice (w := 17) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s10_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s10_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (252645135,4,[0,3,1,4],false) := mkSlice (w := 0) s10_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_5 : SliceProp true s10_R s10_T (4278190335,5,[0,1,2,3],false) := mkEqSlice (src := 3) (dst := 4) s10_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_6 : SliceProp true s10_R s10_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_7 : SliceProp true s10_R s10_T (16711935,4,[1,2,4,0],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_8 : SliceProp true s10_R s10_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(2863267840,4,[1,2,3],false),(2694881440,4,[1,3,4],false),(3435973836,5,[0,2,3,4],false),(252645135,4,[0,3,1,4],false),(286331153,4,[2,3,4],false),(4278190335,5,[0,1,2,3],false),(572662306,4,[3,2,4],false),(16711935,4,[1,2,4,0],false),(858993459,6,[0,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_8
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,0,1)]),(2,[(1,0,1)]),(0,[(2,0,2)]),(2,[(2,0,1)]),(1,[(2,0,1)]),(3,[]),(1,[]),(4,[(2,0,1)]),(4,[]),(5,[]),(0,[]),(2,[(0,2,3)]),(6,[]),(2,[]),(7,[]),(8,[(2,1,2)]),(8,[(0,1,3)]),(8,[(3,2,3)]),(8,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,4,5,16,17,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s10_QM : List Nat := [1,2,4,16,32,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 20 20 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,6,7,9,2,8,11,14,4,15,10,21,20,22,23],[24,25,26,27,12,31,3,5,13,28,29,16,17,30,18,19]]
def s10_d_4 : List (List Nat) := [[y0,y3m,y3,y2],[y8,yc,y3,yY,y2],[y3n,y1,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[y0,yg,y3,yY,y2],[yc,y0,y3,yY,y2],[y8,yc,y4,y3,y2],[yc,y4,y0,y1e,y3,y2],[yy,yc,y4,y0,y3,y2],[y8,y1,y0,y3,yY,y2],[y1,yr,y0,y3,yY,y2],[yy,y1,y0,y3,yY,y2],[y3o,y1,y4,y0,y3,y2],[y1,y4,y0,y3,y0W,y2],[y1,y4,y0,y3,yM,y2],[y1,y4,yr,y0,y1e,y3]]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 47 [0xe1005bb002b51e01,0x3311329cb1b0e190,0xb50401b40216961b,0xb19b710b653]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 12 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[y4,y0,yg,y3,y2],[yc,y4,y0,y3,y2],[y1,y0,y3,yY,y2],[y1,y4,y0j,y0,y3,y2],[y8,y1,y4,y0,y3,y2],[y1,y4,yr,y0,y3,y2],[y1,y4,y0,y1e,y3,y2],[yy,y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 12) (nx := s10_x_5) (decHints s10_P 290 [0xb42b543500335112,0x72121233150045d,0x19170072e0303310,0x1233133131313313,0x31296969461b9691,97802981228024754,0x805084040401b12b,0x7b151816b1a1e0,0x20250088b00a0e41,0xa54268250e204233,0x221231eb0021122a,0x211226552432030,0x1120c6b3b2322fb0,0x272004233202323,0x1c7b325426825211,0xb10012311a22c200,0x4a68a5606064b77a,0xb007ab12129b7aa5,0x655660060b0070b0,0x3c8b5b770b002112,45067]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
def s10_x_6 := toC16 s10_d_6
theorem s10_n_6 : 8 = s10_d_6.length := rfl
def s10_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s10_l_7 : LevelN true s10_T 7 s10_d_7 := levelStep_fast (nl := 8) (nx := s10_x_6) (decHints s10_P 43 [0x343431b32b0e3434,0x84c43b8483343434,0xb3736b35b34b8474,571255]) s10_cfg s10_l_6 s10_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 8 := lowSearch s10_B s10_l_7 (by decide +kernel)

def s11_T := 0x1a1a1a1a1a1a1a1a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[y1,y1D],[y2k,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[y1,yF,y0],[y0V,y1,y0],[y1,y09,y0],[yL,y1,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T := 0x1818181818181818
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16]
def s12_QM : List Nat := [1,2,4,32,64,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 63 2 6 64 65 4095 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
def s12_d_2 : List (List Nat) := [[y1d,yF,y0],[y1,y4,y0U],[y1,y4,y0K],[y1,y4,y1C],[y1,y1D,y4],[y1,y0q,y0],[y2l,y1,y0],[y1,y3p,y0],[y2m,y1,y0],[yc,yi,y4],[y4,y2k,y0],[y3q,y4,y0],[yZ,y4,y0],[yA,y4,y0],[yf,yL,y1]]
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 15 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[y1d,y1,y4,y0],[y1,y4,yF,y0],[y03,y1,y4,y0],[y0V,y1,y4,y0],[ya,y1,y4,y0],[y1,y4,y0,yg],[yc,y1,y4,y0],[yi,y1,y4,y0],[y1,y09,y4,y0],[y1,y4,y0,y6],[yf,y1,y4,y0],[yL,y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 15) (nx := s12_x_2) (decHints s12_P 18 [0xb0ba119876543200,28423090]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 12 = s12_d_3.length := rfl
def s12_d_4 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 12) (nx := s12_x_3) (decHints s12_P 12 [0xba1987654320]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T := 0x1af81af81af81af8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (61455,5,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (50115,4,[0,1,3],false) := mkEqSlice (src := 1) (dst := 2) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(43690,4,[1,2,3],false),(61455,5,[0,1,2],false),(65280,4,[0,1,2],false),(13107,4,[2,0,3],false),(50115,4,[0,1,3],false),(52428,3,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(1,1,0)]),(4,[]),(2,[(1,0,1)]),(3,[(0,1,2)]),(0,[(1,2,0)]),(5,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,9,11,12],[0,1,2,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,64,128,512,2048,4096]
def s13_QM : List Nat := [1,2,4,256,1024,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 10 10 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,1,2,9,5,14,10,13,4,11,12,6,7,18,8],[15,16,17,20,25,31,19,21,22,23,24,26,27,28,29,30],[32]]
def s13_d_3 : List (List Nat) := [[yc,y0q,y0,y3],[yc,y1f,y0,y3],[yc,y1G,y4,y3],[y1,y1f,y0j,y0],[y3r,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 5 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[y1,y4,y0,y0U,y3],[y1,y4,y0K,y0,y3],[y1,y4,y3s,y0,y3],[yc,y03,y4,y0,y3],[yc,ya,y4,y0,y3],[ya,y1,y0q,y0,y3],[y1,y0q,y0,y3],[y2l,ya,y1,y0,y3],[y3t,y1,y4,y0,y3],[y3u,y1,y4,y0,y3],[yc,y0L,y4,y0,y3],[y0L,y1,y1f,y0,y3],[y1,y1f,y0,y3],[y3v,y0L,y1,y0,y3],[y1G,y1,y4,y0,y3],[y0L,y1,y4,y0j,y0],[yZ,y1,y4,y0,y3],[y1E,y1,y4,y0,y3],[y1,y4,y3w,y0,y3],[y3x,y1,y4,y0,y3],[y1,y3y,y4,y0,y3],[y2n,y1,y4,y0j,y0],[y1H,y1,y4,y0,y3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 5) (nx := s13_x_3) (decHints s13_P 38 [0xa215979177011320,0xb81b4ba4b2b1b10b,0x2260292080b21b1]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 23 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[y03,y1,y4,y0,y3],[ya,y1,y4,y0,y3],[yc,y1,y4,y0,y3],[y0L,y1,y4,y0,y3],[y1,y4,y0,y6,y3],[yL,y1,y4,y0,y3],[y2n,y1,y4,y0,y3],[y1,y4,y0j,y0,y3]]
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 23) (nx := s13_x_4) (decHints s13_P 159 [0xe010b334a4750e01,0xb56b45b106414181,0x60600bb223b00117,0xe068023320014410,0x1eb4db4cb10308b0,0x8b002b00fb223b1,0x400c1939b32b030,0x5233211415150e1,0x51412c2250e151c0,0x4c225333c0041411,0x3b3ab0e31144131,0x5e2ab3514139b05c]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 8 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 8) (nx := s13_x_5) (decHints s13_P 24 [0x161030800b0a0701,37622683742555]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T := 0xaffc8800affc88
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (2694881440,4,[1,3,4],false) := mkSlice (w := 5) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (202116108,4,[0,3,4],false) := mkSlice (w := 2) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (16711935,4,[0,4,1,2],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (65535,4,[1,3,2,0],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(2694881440,4,[1,3,4],false),(202116108,4,[0,3,4],false),(286331153,5,[2,3,4],false),(16711935,4,[0,4,1,2],false),(65535,4,[1,3,2,0],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_4
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,2)]),(2,[]),(0,[]),(3,[]),(1,[]),(4,[]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,7,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,2,4,5,6,8,9,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,128,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s14_QM : List Nat := [1,2,4,16,32,64,256,512,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 262143 14 18 262144 (ofL [0x40001000040001,281476050456576,4398063288384,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,4095]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[4,0,1,6,8,5,7,12,9,13,14,15,16,17,2,3],[18,10,11]]
def s14_d_4 : List (List Nat) := [[y0,y3,y1I,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [33]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 1 = s14_d_4.length := rfl
def s14_d_5 : List (List Nat) := [[y0,y3,y7,y2,yo],[y4,y0,y3,y7,y2,y9],[yy,y4,y0,y3,y7,y2],[y1,y0,y3,y2,yo,y9],[y2o,y1,y0,y3,y2,yo],[y1,y4,yp,y3,y2,y9],[yG,y1,y4,y3,y2,y9]]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 1) (nx := s14_x_4) (decHints s14_P 19 [0x2021224b1172113b,135185]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 7 = s14_d_5.length := rfl
def s14_d_6 : List (List Nat) := [[y4,y0,y3,y7,y2],[y1,y0,y3,y2,yo],[y1,y4,y0,y1e,y3,y2],[y1,y4,y0,y3,y2,y9],[y2o,y1,y4,y0,y3,y2],[yy,y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 7) (nx := s14_x_5) (decHints s14_P 192 [0x2052110020202112,0xe012122e12122007,0x7102e1515a3930,0x2121261210010101,0x22641b0b41212121,0x3203310305311e06,0x3163253124420306,0x80b101089334340e,0x4355b12162b22020,0x20e0315130330e43,0x6b1b3380e3211202,0x426240011040e3,0x343447ba33842112,4]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
theorem s14_n_6 : 6 = s14_d_6.length := rfl
def s14_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 6) (nx := s14_x_6) (decHints s14_P 20 [0x656560e09ee077e0,185137341797]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T := 0xacacacacacacacac
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,32,128]
def s15_QM : List Nat := [1,2,16,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 15 4 4 16 4369 65535 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_2 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 3 := lowSearch s15_B s15_l_2 (by decide +kernel)

def s16_T := 0xe8e8e8e8e8e8e8e8
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,32,64,128]
def s16_QM : List Nat := [1,2,4,16]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T := 0xfeeafeeafeeafeea
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(21845,4,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,9,10,11,12,13,14,15],[0,2,4,8])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,512,1024,2048,4096,8192,16384,32768]
def s17_QM : List Nat := [1,4,16,256]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 15 12 4 16 18764998447377 0xffffffffffff s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [992]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T := 0xeeeafef0eeeafef0
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3342387,3,[0,2,4],false) := mkSlice (w := 0) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1431655765,4,[1,2,3,4],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (252645135,4,[0,3,1,4],false) := mkSlice (w := 0) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3435934515,5,[2,0,1,3],false) := mkEqSlice (src := 1) (dst := 4) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(3342387,3,[0,2,4],false),(1431655765,4,[1,2,3,4],false),(252645135,4,[0,3,1,4],false),(3435934515,5,[2,0,1,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[4,5,6,7,9,10,11,12,13,14,15,17,19,21,22,23,25,26,27,29,30,31],[0,1,2,3,8,16,18,20,24,28])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s18_QM : List Nat := [1,2,4,8,256,65536,262144,1048576,16777216,268435456]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 4 4 1023 22 10 1024 (ofL [0x4010040100401,0x4010040100401,0x4010040100401,1074791425]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,4,5,6,7,8,9,10,11,12,13,16,14,15],[17,18,19,20,21,22,3]]
def s18_d_3 : List (List Nat) := [[yF,yg,ye,y2],[yF,y0,y1J,y3],[y1,yF,y3z,y2],[y1,y2p,y0,y2],[y0C,y1,y4,ye],[y3A,y0,ye,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 6 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[y1K,y1,y4,y0,y2],[yF,y0,yg,y3,y2],[yF,y0,y3,y7,y2],[y0a,yF,y0,y3,y2],[y1,y3B,yF,y0,y2],[y1K,y1,yF,y0,y2],[y1,yF,y0,ye,y2],[y1g,y1,yF,y0,y2],[y0V,y1,y0,ye,y2],[y1,y4,yg,ye,y2],[y1,y4,y0,y1J,y3],[y0C,y1,y4,y0,y3],[y1,y4,y6,ye,y2],[y1L,y1,y0,y3,y2],[y1,y3C,y0,ye,y2],[y1L,y1,y0,ye,y2],[y1,y4,ye,y2,yb],[yO,y4,y0,y3,y2],[y3D,y1,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 6) (nx := s18_x_3) (decHints s18_P 10 [581015319875]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 19 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[y1,y4,yF,y0,y3,y2],[y1,yF,y0,y3,y2],[y0V,y1,y0,y3,y2],[y1,y4,y0,yg,y3,y2],[y1,y4,y0,y3,y7,y2],[y1,y4,y0,y3,y2,yE],[y0a,y1,y4,y0,y3,y2],[y1,y4,y0,y6,y3,y2],[y1,y4,y0,y3,y2,yo],[y1,y4,y0,y3,ye,y2],[y1,y4,y0,ye,y2],[y1g,y1,y4,y0,y2],[y1,y4,y0,y3,y2,yb],[ym,y1,y4,y0,y3,y2],[y1,y4,y0,y3,y2,y9],[yy,y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 19) (nx := s18_x_4) (decHints s18_P 54 [0xa98761151400300,0xb654b3b1b400b001,0x6b22b21b0b905b02,0x18b0a002028b007b,700571]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 16 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 16) (nx := s18_x_5) (decHints s18_P 41 [0x8101702161501430,0xb0bb00b2e020a091,0x6b05b22b24b023b1,1968]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T := 0xff8a8000ff8a8
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1145324612,5,[2,3,4],false) := mkSlice (w := 2) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (286331153,5,[2,3,4],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (168430090,3,[1,4,3],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
def s19_Z : List SliceD := [(1145324612,5,[2,3,4],false),(286331153,5,[2,3,4],false),(11141290,4,[1,2,4],false),(65535,4,[0,2,3,1],false),(168430090,3,[1,4,3],false)]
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
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,2),(3,1,3)]),(1,[(2,0,1),(1,3,2)]),(0,[(0,0,2),(1,3,1)]),(1,[(0,0,2),(1,3,1)]),(0,[(1,0,2),(0,1,3)]),(1,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,1,2),(3,0,3)]),(4,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(1,[(2,0,1)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(0,[(1,0,2)]),(1,[(2,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(1,[(3,0,2)]),(1,[(1,1,2)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,11,12,13,14,15,16,17,18,19],[0,1,2,4,6,8,9,10,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,32,128,2048,4096,8192,16384,32768,65536,131072,262144,524288]
def s19_QM : List Nat := [1,2,4,16,64,256,512,1024,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 27 27 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,2,3,12,1,4,17,27,10,31,6,13,28,29,30,34],[35,18,21,23,14,32,33,15,19,24,5,7,8,9,11,16],[36,37,38,39,40,41,42,20,43,22,44,45,25,26]]
def s19_d_4 : List (List Nat) := [[yq,y4,y0,y2,yE],[yq,y1,y4,y0,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[y4,y0,y3,y2,yE,yb],[y1,y4,y3,ye,y2,yb],[yj,y1,y4,y3,ye,y2],[y1,y4,y0,ye,y2,y9],[y1,y4,y0,y3,y2,y06],[y00,y1,y4,y0,y3,y2],[y1,y4,y0,y3,y2,yK],[y8,y1,y4,y3,y2,yb],[y8,yy,y1,y4,y0,y2],[y1,y4,y0,y3,yM,y2],[y1,y4,y0,yM,y2],[y1,y4,y0,y3E,y2,yb],[yq,y1,y4,y0,y3,y2],[yq,y1,y4,y0,y2,yb],[yq,y1,y4,y0,y2],[y1,y4,y0,y3,y0b,y2],[y1,y4,y0,y3,y01,y2],[yG,y1,y4,y0,y3,y2],[y1,y4,y0,y1h,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 42 [0xaa51540fb5217140,0x14052c1c1e20ca22,0x403c5858570e5858,5]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 19 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[y4,y0,y3,y2,yE],[y1,y4,y0,y3,ye,y2],[y8,y1,y4,y0,y3,y2],[y1,y4,yr,y0,y3,y2],[y1,y4,y0,y3,y2,yb],[yj,y1,y4,y0,y3,y2],[ym,y1,y4,y0,y3,y2],[y1,y4,y0,y3,y2,y9],[yy,y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 19) (nx := s19_x_5) (decHints s19_P 284 [0xe11e040046e041e0,0x101e10e09e123721,0xb9b04040b9b0b110,0x13b312b1b0e13110,0x430e03401102ab92,0x3cb0e123bb213114,0x35b134b1131cb4c3,0x4020422102012103,0x26c5c2130e233042,73876602382065938,0x46406b0466b66b1,0x1917c10e23234b1b,0xe034011033ac9c8c,0xe36313bc1224430,0x233232bdbcc33db,0x24420e0240020e12,0x7b227b7b2212dc16,0x10108b0e1231e2ec,0x313b04048beb8beb,0x1e10112120e1fc39,0x320d24420e024002,0x215b1222d1d25e12,17]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 9 = s19_d_6.length := rfl
def s19_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 9) (nx := s19_x_6) (decHints s19_P 22 [0x1b1046e044e07de0,0x5b14b1bbab93b12b]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T := 0x6e6e6e6e6e6e6e6e
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,32,64]
def s20_QM : List Nat := [1,16,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3]]
def s20_d_1 : List (List Nat) := [[y1,y2h],[y2i,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_1 : LevelN true s20_T 1 s20_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 0) rfl rfl (by decide +kernel)
def s20_x_1 := toC16 s20_d_1
theorem s20_n_1 : 2 = s20_d_1.length := rfl
def s20_d_2 : List (List Nat) := [[ya,y1,y4],[yc,y1,y4],[y1,y09,y4],[yf,y1,y4]]
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 2) (nx := s20_x_1) (decHints s20_P 2 [16]) s20_cfg s20_l_1 s20_n_1 rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 4 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[y1,y4,y0]]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 4) (nx := s20_x_2) (decHints s20_P 4 [12816]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T := 0x1ff81ff81ff81ff8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (21845,4,[2,3,1],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (13107,4,[2,3,0],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (61455,5,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s21_B s12_B s12_L (by decide +kernel)
def s21_Z : List SliceD := [(21845,4,[2,3,1],false),(43690,4,[1,2,3],false),(13107,4,[2,3,0],false),(52428,4,[0,2,3],false),(61455,5,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_4
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12],[0,1,2,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096]
def s21_QM : List Nat := [1,2,4,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[4,0,1,2,3,5,6]]
def s21_d_5 : List (List Nat) := [[y1,y4,y0j,y0,y3],[y1,y4,y0,y3,ye]]
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 20 [0x321216e043432121,7210036]) s21_cfg (LevelN_nil true s21_T 4) rfl rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 2 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 2) (nx := s21_x_5) (decHints s21_P 24 [0x4343212121212121,6636355]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T := 0x3efffc003efffc0
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,20,21),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (2863311530,7,[1,2,3,4],false) := mkSlice (w := 1) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(2863311530,7,[1,2,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,24,25],[0,1,2,3,4,5,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s22_QM : List Nat := [1,2,4,8,16,32,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 8191 19 13 8192 (ofL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [126944]) s22_cfg (LevelN_nil true s22_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T := 0x1ad81ad81ad81ad8
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (13107,4,[3,2,0],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (255,3,[1,2,0],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (52275,5,[0,1,2],false) := mkEqSlice (src := 1) (dst := 3) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s23_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (61455,5,[0,1,2],false) := mkEqSlice (src := 2) (dst := 3) s23_B s12_B s12_L (by decide +kernel)
def s23_Z : List SliceD := [(13107,4,[3,2,0],false),(65280,4,[0,1,2],false),(43690,3,[1,3,2],false),(61680,3,[3,0,1],true),(255,3,[1,2,0],false),(52275,5,[0,1,2],false),(52428,3,[0,2,3],false),(61455,5,[0,1,2],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_7
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(7,[(3,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,6,7,9,11,12],[0,1,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,64,128,512,2048,4096]
def s23_QM : List Nat := [1,2,4,32,256,1024,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 10 10 511 7 9 512 0x40201008040201 (ofL [0xfffffffffffffff,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,4,5,7,6,10,11,13,14,16,17,18,12,15],[8,19,20,3,9,21,22,23]]
def s23_d_3 : List (List Nat) := [[yc,y4,y0K,y3],[y1H,yi,y4,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4 : List (List Nat) := [[yc,y4,yF,y0,y3],[y1,y4,y1F,y0,y3],[y1,y4,y0K,y0,y3],[y03,y4,y0,yg,y3],[yc,y03,y4,y0,y3],[y2m,y1,y0,y3],[y1,y4,y0j,yg,y3],[ya,y1,y4,y0,y3],[yi,y1,y4,y0j,y3],[y1G,y1,y4,y0,y3],[y3F,y1,y4,y0,y3],[yZ,y1,y4,y0,y3],[y1E,y1,y4,y0,y3],[y1H,y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 11 [8968469481216]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 14 = s23_d_4.length := rfl
def s23_d_5 : List (List Nat) := [[y1,y4,yF,y0,y3],[y03,y1,y4,y0,y3],[ya,y1,y4,y0,y3],[y1,y4,y0,yg,y3],[yc,y1,y4,y0,y3],[yi,y1,y4,y0,y3],[y0L,y1,y4,y0,y3],[y3G,y1,y4,y0,y3],[y1,y4,y0,y6,y3],[yL,y1,y4,y0,y3],[y1,y4,y0j,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 14) (nx := s23_x_4) (decHints s23_P 215 [0x31808b10710e0100,0x3350100122126411,0x5050a9001042243b,0x1331422411055033,0x4b15010101e13191,0xb3122125b4130b13,0x113a742231103501,0xe142211b10150113,0x446640229b2b30,0xe242411e216b334,0xb0e21217b1310160,0x3224003030e0131a,0x450e2540e03bb115,0xb1cb14050030506,0x1e2322424060242b,3]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
theorem s23_n_5 : 11 = s23_d_5.length := rfl
def s23_d_6 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 11) (nx := s23_x_5) (decHints s23_P 24 [0x1b220b4ba93b0870,0x5b227b60206b02b0]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T := 0x3eeffe003eeffe0
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s24_B s13_B s13_L (by decide +kernel)
def s24_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,1,2,3,4,16,20,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s24_QM : List Nat := [1,2,4,8,16,65536,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8191 19 13 8192 (ofL [4504149450301441,0x200100080040020,563018681287680,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [110560]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T := 0xaafca800aafca8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
def s25_Z : List SliceD := [(858993459,5,[0,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,5,7,10,11,12,13,14,15,17,19,21,23],[0,1,2,4,6,8,9,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,32,128,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608]
def s25_QM : List Nat := [1,2,4,16,64,256,512,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 524287 13 19 524288 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,281475513582592]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,127]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [2272]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T := 0x3cffac803cffac8
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (168430090,5,[1,3,4],false) := mkSlice (w := 1) s26_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (1431655765,7,[2,1,4,3],false) := mkSlice (w := 0) s26_B s23_B s23_L (by decide +kernel)
def s26_Z : List SliceD := [(168430090,5,[1,3,4],false),(1431655765,7,[2,1,4,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,6,7,9,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,1,2,4,5,8,10,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def s26_QM : List Nat := [1,2,4,16,32,256,1024,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 2 2 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0,1]]
def s26_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 11 [0x15e05e12e0100fe0,30]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T := 0x3ccfbc803ccfbc8
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) s27_B s23_B s23_L (by decide +kernel)
def s27_Z : List SliceD := [(1431655765,7,[1,2,3,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,18,19,22,23,24,25],[0,1,2,4,5,10,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,262144,524288,4194304,8388608,16777216,33554432]
def s27_QM : List Nat := [1,2,4,16,32,1024,65536,131072,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [118752]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T := 0xef80ef80ef80ef8
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s28_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s28_B s0_B s0_L (by decide +kernel)
def s28_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(43690,4,[1,2,3],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false)]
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
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(1,0,1)]),(4,[(1,0,1)]),(3,[(2,0,1)]),(4,[(2,0,1)]),(4,[]),(0,[(1,0,1)]),(2,[(1,0,1)]),(3,[]),(0,[(2,0,1)]),(2,[(2,0,1)])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[3,4,5,6,7,9,10,11],[0,1,2,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,16,32,64,128,512,1024,2048]
def s28_QM : List Nat := [1,2,4,256,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 13 13 255 8 8 256 72340172838076673 (ofL [0xfffffffffffffff,15]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[1,0,2,3,4,7,10,13,5,6,8,9,11,12,14,15],[16,17,18]]
def s28_d_4 : List (List Nat) := [[y1g,y1,y4,y3,ye]]
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [1]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 1 = s28_d_4.length := rfl
def s28_d_5 : List (List Nat) := [[y4,y0,yg,y3],[yc,y4,y0,y3],[y1,y0,y6,y3],[yf,y1,y0,y3],[y1,y4,y0,y3,ye],[y1g,y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 1) (nx := s28_x_4) (decHints s28_P 94 [0x1e00e143431e23e0,0x8983e01e103e11e2,0xba0ba54457e09,0x3050636345451e05,0xe02b1b2b1b3e0636,0x70e043430021213,0x75e0734431221007,0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 6 = s28_d_5.length := rfl
def s28_d_6 : List (List Nat) := [[y1,y4,y0,y3]]
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 6) (nx := s28_x_5) (decHints s28_P 28 [0x212103b17212121,0xb06b0565605b64b5,7]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T := 0xeeffa000eeffa0
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (572662306,4,[2,3,4],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (2290649224,4,[2,3,4],false) := mkSlice (w := 3) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (16711935,4,[0,4,1,2],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (3284386755,7,[0,1,3,4],false) := mkEqSlice (src := 1) (dst := 2) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(572662306,4,[2,3,4],false),(84215045,4,[1,3,4],false),(2290649224,4,[2,3,4],false),(1347440720,4,[1,3,4],false),(16711935,4,[0,4,1,2],false),(3284386755,7,[0,1,3,4],false)]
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
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,1,2,3,4,6,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608]
def s29_QM : List Nat := [1,2,4,8,16,64,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 6 6 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,65535]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3,4,5]]
def s29_d_6 : List (List Nat) := [[y1,y4,y0,y3,y2]]
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 21 [0x131125e028e01de0,362187461422]) s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 7 := lowSearch s29_B s29_l_6 (by decide +kernel)

def stop_T := 0x5f5e5cfc5f0a5cf8
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[5,1,0,2,4],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (572662306,4,[4,3,2],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (0x55005500550055,4,[5,2,1,4],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (0xff0000000000,3,[1,2,0],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (0xf000f000f000f,4,[0,1,5,4],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (0x3333333300000000,7,[4,3,2,0],false) := mkSlice (w := 32) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (0xaa55aa55aa55aa55,8,[5,1,4,0,2],false) := mkEqSlice (src := 0) (dst := 3) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (0x5555555555555555,7,[3,5,2,1,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (0xa5a5a5a5a5a5a5a5,8,[1,5,3,4,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (3342387,4,[0,2,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (52428,5,[0,2,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (0xaa00aa00000000,4,[1,2,4],false) := mkSlice (w := 33) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (0x33003300330033,6,[5,0,2,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (0x9999999999999999,8,[5,3,4,0,2],false) := mkEqSlice (src := 0) (dst := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (0xaaaa00000000,3,[1,2,3],false) := mkSlice (w := 33) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (11141290,4,[1,2,4],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3233857728,3,[0,4,3],true) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (858993459,7,[4,3,2,0],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (0xff000000000000,4,[1,0,2],false) := mkSlice (w := 48) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (0xf0f0f0f00f0f0f0f,8,[1,4,3,2,0],false) := mkEqSlice (src := 2) (dst := 5) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (0x3300330000000000,3,[4,2,0],false) := mkSlice (w := 40) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (286331153,3,[3,2,4],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (0x33000000330000,4,[5,0,2],false) := mkSlice (w := 16) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (0x505050505050505,4,[1,3,4,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (0xf0f00f0ff0f00f0f,6,[1,3,5,2,0],false) := mkEqSlice (src := 2) (dst := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (0xaaaaaaaa55555555,8,[1,3,4,0,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (65280,3,[1,2,0],false) := mkSlice (w := 8) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (0xcccc3333cccc3333,8,[5,1,3,2,0],false) := mkEqSlice (src := 1) (dst := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[5,0,2,4],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (3435921408,3,[3,0,2],false) := mkSlice (w := 18) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (0xf00ff00ff00ff00f,7,[1,4,5,2,0],false) := mkEqSlice (src := 2) (dst := 3) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (808464432,3,[0,4,3],true) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
def stop_Z : List SliceD := [(0xff00ff00ff00ff,8,[5,1,0,2,4],false),(572662306,4,[4,3,2],false),(0x55005500550055,4,[5,2,1,4],false),(0xff0000000000,3,[1,2,0],false),(0xf000f000f000f,4,[0,1,5,4],false),(0x3333333300000000,7,[4,3,2,0],false),(0xaa55aa55aa55aa55,8,[5,1,4,0,2],false),(0x5555555555555555,7,[3,5,2,1,4],false),(0xa5a5a5a5a5a5a5a5,8,[1,5,3,4,0],false),(3342387,4,[0,2,4],false),(52428,5,[0,2,3],false),(0xaa00aa00000000,4,[1,2,4],false),(0x33003300330033,6,[5,0,2,4],false),(0x9999999999999999,8,[5,3,4,0,2],false),(0xaaaa00000000,3,[1,2,3],false),(11141290,4,[1,2,4],false),(3233857728,3,[0,4,3],true),(13369548,3,[0,2,4],false),(858993459,7,[4,3,2,0],false),(0xff000000000000,4,[1,0,2],false),(0xf0f0f0f00f0f0f0f,8,[1,4,3,2,0],false),(0x3300330000000000,3,[4,2,0],false),(286331153,3,[3,2,4],false),(0x33000000330000,4,[5,0,2],false),(0x505050505050505,4,[1,3,4,5],false),(0xf0f00f0ff0f00f0f,6,[1,3,5,2,0],false),(0xaaaaaaaa55555555,8,[1,3,4,0,2],false),(65280,3,[1,2,0],false),(0xcccc3333cccc3333,8,[5,1,3,2,0],false),(0xcc00cc00cc00cc,5,[5,0,2,4],false),(3435921408,3,[3,0,2],false),(0xf00ff00ff00ff00f,7,[1,4,5,2,0],false),(808464432,3,[0,4,3],true)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,2,3),(1,1,3)]),(0,[(2,2,3),(1,1,3),(3,2,0)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,3,2),(1,4,1)]),(6,[(1,1,4),(3,3,0)]),(7,[(1,3,2),(1,0,1),(0,5,6)]),(7,[(1,3,2),(0,5,1)]),(8,[(1,0,4),(1,2,1),(0,5,6)]),(9,[(2,0,1)]),(9,[]),(10,[(1,0,2)]),(0,[(2,2,3),(3,2,0)]),(11,[]),(1,[(1,1,0)]),(5,[(0,3,0),(2,4,2),(1,5,1)]),(12,[(1,1,0),(0,2,4)]),(7,[(1,3,2),(0,5,1),(1,6,0)]),(5,[(1,2,1)]),(12,[(0,1,2)]),(1,[(2,2,1)]),(7,[(1,3,2),(3,0,1)]),(7,[(1,3,2),(1,0,1)]),(13,[(1,3,1),(1,1,2)]),(14,[]),(7,[(1,0,1)]),(7,[(3,0,1)]),(5,[(3,3,2),(1,4,1)]),(11,[(1,0,1)]),(10,[(2,0,1)]),(10,[(0,0,1)]),(5,[(0,3,2)]),(5,[(3,3,2)]),(10,[(2,1,2)]),(12,[(1,2,3)]),(15,[(1,0,1)]),(10,[(3,1,0),(1,3,2)]),(5,[(2,2,0)]),(15,[]),(8,[(1,0,4),(0,5,1)]),(7,[(1,3,2),(2,5,1)]),(8,[(1,0,4),(2,5,1)]),(8,[(1,0,4),(3,2,1)]),(7,[(1,2,0),(0,5,4)]),(7,[(1,2,0),(2,5,4)]),(16,[]),(7,[(2,2,4),(1,5,3)]),(5,[(2,3,2)]),(8,[(1,0,4),(1,2,1),(3,4,6)]),(17,[]),(10,[(3,0,1)]),(18,[(0,3,2)]),(19,[]),(12,[(3,1,2)]),(11,[(2,0,1)]),(0,[(3,2,0),(1,1,3)]),(0,[(1,2,0),(1,1,3)]),(20,[(1,0,3)]),(19,[(1,0,2)]),(19,[(1,0,1)]),(0,[(3,2,0),(0,3,4)]),(10,[(3,2,0)]),(21,[]),(0,[(0,2,4),(1,5,1),(2,6,3)]),(5,[(0,3,0),(2,4,2)]),(10,[]),(7,[(2,3,2),(1,0,1)]),(22,[]),(10,[(1,1,2)]),(5,[(0,3,0),(1,4,1)]),(23,[]),(0,[(1,2,0),(1,1,3),(0,6,5)]),(10,[(3,0,2)]),(5,[(2,2,1)]),(5,[(0,2,0),(1,2,0),(3,4,5)]),(7,[(1,1,0),(1,3,2),(1,2,0)]),(10,[(2,1,2),(1,3,0)]),(18,[(1,2,1),(2,4,0)]),(7,[(2,2,0),(1,5,3)]),(24,[]),(5,[(0,2,0)]),(10,[(3,0,2),(1,3,1)]),(10,[(0,1,2)]),(10,[(2,1,2),(3,3,0)]),(5,[(0,2,0),(1,4,1)]),(25,[(1,1,2)]),(5,[(1,2,0),(3,1,4)]),(5,[(2,2,0),(3,4,3)]),(7,[(1,2,0)]),(7,[(1,3,2)]),(7,[(2,3,2)]),(7,[(1,0,4)]),(8,[(1,0,4)]),(8,[(2,0,4)]),(8,[(2,2,4)]),(8,[(1,2,3)]),(8,[(3,2,3)]),(8,[(1,2,1)]),(13,[(1,3,1)]),(0,[(2,2,3)]),(7,[(1,3,2),(1,2,0)]),(7,[(1,3,2),(1,2,4)]),(13,[(1,4,2)]),(5,[(3,2,0)]),(13,[(1,1,2)]),(7,[(1,3,4)]),(5,[(0,3,2),(3,4,0)]),(7,[(1,3,4),(3,0,5)]),(7,[(1,2,4)]),(7,[(3,2,4)]),(0,[(0,2,3),(3,5,4)]),(5,[(0,3,0)]),(10,[(1,0,1)]),(5,[(1,3,2),(0,4,0)]),(0,[(2,2,3),(2,1,3)]),(18,[(2,3,2),(1,4,1)]),(6,[(2,2,3)]),(6,[(2,0,3)]),(8,[(3,4,3)]),(8,[(1,4,3)]),(8,[(0,2,3)]),(8,[(2,2,3)]),(12,[(2,1,2)]),(26,[(1,0,4)]),(0,[(1,1,3),(0,5,0)]),(0,[(1,1,3),(2,5,0)]),(5,[(2,3,2),(3,4,0)]),(0,[(0,3,4),(1,1,5)]),(10,[(2,0,1),(3,3,2)]),(0,[(2,2,3),(3,5,4)]),(8,[(1,2,1),(3,4,5)]),(18,[(2,3,2)]),(10,[(3,0,1),(1,3,2)]),(5,[(1,2,0)]),(5,[(3,3,2),(3,4,0)]),(27,[]),(0,[(1,1,3),(0,2,5)]),(12,[]),(28,[(1,4,2)]),(29,[]),(0,[(1,1,3)]),(0,[(3,3,4)]),(0,[(3,2,0)]),(0,[(1,2,0)]),(5,[(1,3,1),(0,2,4)]),(30,[]),(10,[(3,1,2)]),(10,[(2,0,2),(3,3,1)]),(28,[(2,1,3)]),(5,[(0,3,0),(1,4,2)]),(5,[(0,3,0),(3,4,2)]),(6,[(1,3,4)]),(0,[(0,2,4)]),(5,[(3,3,0),(1,4,2)]),(5,[(0,1,2)]),(29,[(1,1,0)]),(5,[]),(5,[(3,2,0),(1,1,0)]),(5,[(1,1,0),(0,2,4)]),(5,[(1,1,0),(3,2,4)]),(7,[(1,1,0),(1,2,0)]),(18,[(1,2,1)]),(18,[(2,2,1)]),(18,[(1,2,0)]),(18,[(2,2,0)]),(18,[(2,2,1),(3,4,3)]),(18,[(2,2,1),(1,4,0)]),(18,[(1,2,0),(1,1,0)]),(18,[(1,2,0),(3,1,4)]),(18,[(2,2,0),(1,4,1)]),(0,[(3,2,0),(3,3,4)]),(12,[(2,2,0)]),(28,[(1,1,3)]),(0,[(1,1,3),(3,3,4)]),(25,[]),(31,[]),(5,[(1,3,2)]),(7,[]),(0,[(0,2,3)]),(8,[]),(13,[]),(7,[(3,3,4)]),(7,[(3,0,4)]),(32,[]),(0,[(0,3,4)]),(5,[(2,3,0)]),(5,[(3,3,0)]),(5,[(1,1,0)]),(5,[(3,1,0)]),(18,[]),(18,[(1,1,0)]),(28,[]),(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,5,6,7,10,11,12,14,17,19,24,25,26,27,28,30,34,35,36,37,38,39,42,43,44,46,49,50,51,52,54,56,57,58,59,60,62],[0,1,2,8,9,13,15,16,18,20,21,22,23,29,31,32,33,40,41,45,47,48,53,55,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,32,64,128,1024,2048,4096,16384,131072,524288,16777216,33554432,67108864,134217728,268435456,1073741824,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,4398046511104,8796093022208,17592186044416,70368744177664,562949953421312,0x4000000000000,0x8000000000000,4503599627370496,0x40000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000]
def stop_QM : List Nat := [1,2,4,256,512,8192,32768,65536,262144,1048576,2097152,4194304,8388608,536870912,2147483648,4294967296,8589934592,1099511627776,2199023255552,35184372088832,0x800000000000,281474976710656,9007199254740992,0x80000000000000,0x2000000000000000,0x8000000000000000]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 195 195 67108863 38 26 67108864 (ofL [4503599694479361,17592186306560,68719477760,0x40000010000004,70368745226240,274877911040,72057595111669776,281474980904960,1099511644160,0x400000100000040,0x4000001000000,4398046576640,17179869440,4503599694479361,17592186306560,68719477760,4]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,4,13,5,54,3,15,67,47,0,12,6,20,81,26,30],[27,39,31,72,35,32,36,64,9,60,179,1,101,53,91,158],[38,33,52,75,11,63,22,49,93,7,16,139,37,142,51,28],[68,24,194,70,110,92,177,58,69,40,21,94,56,84,82,23],[180,143,144,181,191,48,105,141,57,163,14,164,90,137,41,145],[42,117,186,74,8,121,34,66,111,114,198,202,80,126,199,213],[219,220,98,133,205,211,218,29,277,55,71,325,201,210,204,217],[19,221,240,62,176,197,208,214,222,224,290,107,200,203,209,212],[18,223,227,239,245,46,258,260,263,267,281,282,301,73,316,88],[345,196,216,215,225,226,232,238,255,256,257,259,268,293,303,309],[313,96,311,207,206,228,229,234,236,241,242,244,246,261,262,265],[269,270,272,273,276,278,279,284,286,289,304,314,320,322,323,324],[327,328,329,103,113,357,388,392,147,478,178,195,230,231,243,248],[250,251,252,253,264,266,271,274,275,288,291,294,298,299,300,305],[308,310,312,319,321,326,330,331,332,333,235,363,386,387,390,391],[398,399,400,404,407,408,409,419,422,450,463,154,483,485,491,494],[184,247,249,296,307,65,317,318,86,95,233]]
def stop_d_3 : List (List Nat) := [[y8,y2q,y6,y2]]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := rfl
def stop_d_4 : List (List Nat) := [[yH,y8,y0D,y6,y2],[y8,ya,y6,y1i,y2],[y8,y0c,y6,y7,y2],[y8,ya,yU,y7,y2],[y8,y0X,y6,y7,y2],[y2q,y0,y6,y3,y2],[y3H,y0,y6,y3,y2],[y1M,y0,y6,yd,y2],[y0E,y0,y6,yd,y2],[y1j,y0,y6,yd,y2],[yk,yC,y0,yd,y2],[yA,y0,y04,yd,y2],[yA,y0,yd,y1N,y5],[yA,y0,y1k,yd,y2],[y1,y0,yI,yd,y1N],[y8,yc,y0E,y6,y2],[yq,yc,yk,y6,y2],[y0c,y1O,y0,y3,y2],[y0c,y4,y1P,y3,y2],[y0c,y4,y0,y1l,y2],[y8,yt,yk,y6,y2],[y8,yt,y1,yU,y2],[y1,yp,y0,y0r,yu],[y1,y4,yp,y0M,yu],[y1m,y1,y0,y9,yu],[y0E,yV,yw,y0,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decHints stop_P 2 [57503]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 26 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[y8,y0D,y6,y7,y2,y5],[yH,y0D,y0,y6,y3,y2],[ya,y6,y7,y2,yK,y5],[y8,ya,yI,y6,y7,y2],[yN,y8,ya,y6,y7,y2],[y8,ya,y6,y7,y2,yu],[yH,y8,ya,y6,y7,y2],[ya,y6,y7,yb,y9,y5],[yq,ya,y6,y7,y2,y5],[ya,y0,y6,y3,y1i,y2],[y0c,y0,y6,y3,y7,y2],[ya,y0,yU,y3,y7,y2],[yR,ya,y0,y6,y7,y2],[y0X,y0,y6,y3,y7,y2],[ya,y0,y6,yJ,y7,y2],[y8,y0c,y4,y0,y7,y2],[y8,y0X,y4,y0,y7,y2],[yH,y8,y0D,y4,y0,y2],[y0F,y4,y0,y7,y9,y5],[y0c,y4,y0,y7,y2,y9],[y0X,y4,y0,y7,y2,y9],[yH,y0D,y4,y0,y2,y9],[y3I,y0c,y0,y3,y7,y2],[ya,y6,y0d,y3,ye,y2],[y2r,y1,y6,y3,y2,y5],[y8,ya,y6,y0d,y3,y2],[y8,ya,y1,y6,y07,y2],[yq,ya,y1,y6,y2,yh],[y2s,ya,y0,y6,y3,y2],[ya,y0,y6,y2t,y3,y2],[yq,y0Y,y1,y4,y0,y2],[y1j,y0,yg,y6,y3,y2],[yq,yk,y4,y0,yg,y2],[yk,yC,y0,yg,y3,y2],[yk,y4,y0,y1Q,y3,y2],[yA,y0,y6,yd,y2,yh],[y1,y0,y6,yd,y07,y2],[yO,y0,y6,yd,y2,y5],[yk,y0,y6,yd,y2],[y1,y0,y0Z,y6,yd,y2],[yk,y0,y6,y3,yd,y2],[y1,y0,y1k,y3,yd,y2],[y1,y0,y6,yd,y3J,y2],[yk,y4,y0,yd,y2,yb],[y1,yC,y0,yd,y2,yh],[yj,yk,y4,y0,yd,y2],[y1R,yA,y0,y6,yd,y2],[yA,y0,y1S,yd,y2,y5],[yA,y0,y6,yd,y2,y0s],[y1,y0,y6,yd,y1N,y5],[y1,y0,y1S,yI,yd,y2],[y1,y0,y6,yd,y3K,y2],[y1,y0,y1k,y6,yd,y2],[y1,y0,y1k,yd,y2],[y1,y0,yd,y3L,y2,y5],[y1,y4,y0,y3M,yd,y5],[y1,yC,y0,yd,y2,y0s],[y1,y4,y0,yd,y2,y3N],[y3O,y1,y4,y0,yd,y2],[yc,yA,y0,y04,y3,y2],[yc,y1M,y0,y6,y3,y2],[y8,yc,y1,y6,y07,y2],[y1,y0k,y6,y3,yb,y5],[yq,yc,y1,y6,y2,yh]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 68 [0xc32ff1fa3f65f0c9,0x1f00a3f065f14f00,0x50c32fa3f5032f0f,0x2f113f0065f65f5,0x2f0b0b0eec0b324f,0xdb0b92f92f0c91f0,0xb34f86fb3f02f86f,0xf91f02f0b24f34f0,0xf9c91fa00df91fb3,0x2f23fa02f13fdb92,10]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[yc,yk,y6,y3,y2,yb],[yj,yc,yk,y6,y3,y2],[yc,y0E,y0,y6,y3,y2],[yc,y1j,y0,y6,y3,y2],[yc,yk,y0,yP,y3,y2],[y1,y4,y0,y0t,yM,y2],[yc,yk,y4,y0,yM,y2],[yq,y1,y4,y0,y0t,y2],[yq,yc,yk,y4,y0,y2],[yc,yk,yC,y0,y3,y2],[yk,y4,y0,yd,y2,y1n],[y0c,y10,y4,y0,y3,y2],[yc,yk,y1O,y0,y3,y2],[yc,yk,y4,y1P,y3,y2],[yc,y2u,yk,y4,y3,y2],[yc,yk,y4,y0,y1l,y2],[yx,y11,y0,y7,y2,y5],[y0G,y0,y6,y7,y2,y5],[y0N,y1,y0,y6,y7,y2],[y1,y0,y0e,y04,y3,y2],[yZ,y0,yU,y3,y7,y2],[yR,yZ,y0,y6,y7,y2],[y8,yt,y1,y6,y2,yu],[y8,y1,y0,y6,y1i,y2],[y8,yk,y0,y6,y7,y2],[y8,y1,y0,yU,y7,y2],[y8,y08,y0,y6,y7,y2],[y1,yz,y0,yU,y3,y2],[yt,yk,y0,y6,y3,y2],[yt,y1,y0,yU,y3,y2],[yx,y1,y0,yU,y7,y2],[y1,y0,y0e,yU,y3,y2],[y12,y6,y7,y2,y9,y5],[yk,y0,y6,y7,y2,y9],[y1,y0,yU,y7,y2,y9],[y0N,y1,y0,yU,y7,y2],[y8,yt,yk,y4,y0,y2],[y1,y4,y0,y2v,y2,yu],[yt,yk,y4,y0,y2,y9],[y1,y4,y0,y1o,yM,y5],[y1,yp,y0,y7,y0r,y5],[y1,y4,yp,y7,y0M,y5],[y1,y4,yp,y0,y0u,yu],[yk,y4,yp,y0,y7,y2],[y1m,y1,y0,y7,y9,y5],[y1,y0,y0r,y9,yu],[y1,y4,y0,y0M,y9,yu],[y1m,y1,y0,y3,y2,yu],[y1p,y1,y0,y2w,y2,yh],[y8,y1,y0,y6,y1q,y2],[y0N,y1,y0,y6,y1q,y2],[y1,y0,yU,y3,y1r,y2],[y3P,y1,y0,y6,y1r,y2],[y8,y0E,y1,y0,y6,y2],[yq,yk,y1,y0,y6,y2],[y13,y1,y0,y6,y3,y2],[y1,y0,y6,y0d,y3Q,y2],[y0O,y1,y0v,y6,y3,y2],[y14,yk,y1,y0,y6,y2],[y14,yk,y1,y0v,y6,y2],[y1,y08,y0,y6,y1T,y2],[yV,y1,yw,y0,y07,y2],[y8,y0E,y1,yw,y0,y2],[yk,y1,y4,y0,yM,yb]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 75 [0x133f23f24f14fa2f,0xc3f42f44f92fa2f1,0x75f0c0c3f42f144f,0xff1f0b0c0c9c65fa,0xb75f0b00c0c0a75,0x3f0cf0f0b91f291f,0x52f0cb2f643fb2f4,0xe143f52f21515fc5,0xf110df52f6b2f250,0xb0a2f23f9c53f54,1660301067]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[y0w,yk,y1,y4,y0,y3],[yk,y1,y4,y0,y1l,yb],[y1,y4,y0,y3R,y0f,y5],[yj,y1,y0,y0f,y0r,y5],[y2x,y1,y4,y0,y0f,y2],[ym,y13,y1,y4,y0,y3],[y1U,yk,y1,y4,y0,y2],[y1U,y13,y1,y4,y0,y2],[y14,yk,yV,y4,y0,y2],[y3S,yk,y1,y0,y3,y2],[y3T,y1,y08,y0,y1T,y2]]
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 26) (nx := stop_x_4) (decHints stop_P 2 [412]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5 : 139 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[yx,y1,y0,y6,yW,y2,y5],[y1,y0,yI,y6,y3,yW,y2],[yN,y1,y0,y6,y3,yW,y2],[y1,y0,y6,yW,y2,y9,y5],[y1,y4,y0,yW,yb,y9,y5],[y0P,y4,y0,yg,y3,y2,y5],[y8,ya,y4,y6,y7,y2,y5],[yx,ya,y4,y0,y7,y2,y5],[y0D,y0,y6,y3,y7,y2,y5],[y8,ya,y6,y7,y2,y5],[ya,y6,y3,y7,y2,yb,y5],[yx,ya,y0,y6,y7,y2,y5],[ya,y0,yI,y6,y3,y7,y2],[yN,ya,y0,y6,y3,y7,y2],[ya,y0,y6,y7,y2,y9,y5],[ya,y0,y6,y3,y7,y2,yu],[yH,ya,y0,y6,y3,y7,y2],[yf,ya,y0,y7,y2,y9,y5],[ya,y4,y0,y7,yo,y9,y5],[ya,y4,y0,y0H,y7,y2,y5],[yB,ya,y4,y0,y7,y9,y5],[ya,y4,y0,y7,y2,yK,y5],[y8,ya,y4,y7,y2,yb,y5],[y8,ya,y4,y0,y7,y2,yu],[yH,y8,ya,y4,y0,y7,y2],[ya,y4,y0,y7,yb,y9,y5],[yq,ya,y4,y0,y7,y2,y5],[y0F,y4,y0,y3,y7,y2,y5],[ya,y4,y0,y01,y7,y2,y5],[ym,ya,y4,y0,y7,y9,y5],[y0P,y4,y0,y7,y2,y9,y5],[ya,y4,y0,y7,y2,y9,yu],[yH,ya,y4,y0,y7,y2,y9],[y0c,y4,y0,y3,y7,y2],[y0X,y4,y0,y3,y7,y2],[yH,y0D,y4,y0,y3,y2],[y1,y0,y6,y3,y3U,y2,y5],[y0I,y1,y6,y3,ye,y2,y5],[y8,y0I,y1,y6,y3,y2,y5],[yx,y0I,y1,y0,y3,y2,y5],[y0I,y1,y0,y3,y2,yb,y5],[y0I,y1,y0,y3,y2,y9,y5],[yx,ya,y1,y6,ye,y2,y5],[ya,y1,yI,y6,y3,ye,y2],[yN,ya,y1,y6,y3,ye,y2],[ya,y1,y6,y3,y2,y06,y5],[ya,y1,y6,y3,y2,yK,y5],[y8,ya,y1,yI,y6,y3,y2],[yN,y8,ya,y1,y6,y3,y2],[ya,y1,y6,y3,yb,y9,y5],[yq,ya,y1,y6,y3,y2,y5],[ya,y1,y6,y3,y2,yb,yh],[ya,y0,y6,y0d,y3,y2],[ya,y1,y0,y6,y3,y07,y2],[y0P,y1,y0,y6,y3,y2,y5],[y0Y,y1,y0,y6,y3,y2],[ya,y1,y0,y0Z,y6,y3,y2],[y2y,y1,y0,y6,y3,y2],[yf,y1s,y1,y0,y3,y2,y5],[yf,y1,y0F,y0,y3,y2,y5],[yf,y0P,y1,y0,y3,y2,y5],[yj,y1V,y1,y4,y0,y3,y5],[y1V,y1,y4,y0,y3,y9,y5],[y2r,y1,y4,y0,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 192 [0x33fd32e9530201b9,0x2ff1f3393bc33a3f,0xbc324f02f13f14f3,0x2f3fc32f033ff1f0,0x40f96f014f92f030,0x910df13f0c06db3f,0xf5a2f14f23f5a3f3,0x2f24f502f3b13ff0,0xf85f55c3f5542f4,0xe092f0555b43f05f,0x5055c3f055023f50,0x585f05a2f50b3f4d,0xf0c00c0c5000c050,0xb0c2f39c0cf0ff0,0xb2ffcbcc2f09bc00,0x63ff1f62f0a3f52f,0x3fd3f24f02f32f4b,0x2fb2f1e07bdb2e0d,0x53fa064f33f1eab6,0xc0063f33f53fa1b,0x1b339c2e3036c03a,0x1e30ab0c0e3fb1f0,22274585344]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[y1s,y1,y4,y0,y3,y9,y5],[yq,ya,y1,y4,y0,y2,yh],[y0Y,y1,y4,y0,y3,y2,yb],[y1,y0F,y4,y0,y3,y9,y5],[y1,y0F,y4,y0,y3,y2,yh],[ym,y0Y,y1,y4,y0,y3,y2],[y1,y3V,y4,y0,y3,y2,y5],[y1,y0,yg,y04,y6,y3,y2],[yZ,y0,yg,y6,y3,y2,yh],[y1t,y1,y0,y6,y3,y5],[yk,y0,yg,y6,y3,y2],[y1,y4,y0,y1u,y3,yo,y5],[yB,y1,y4,y0,y1u,y3,y5],[yq,y1,y4,y0,yg,y2,yh],[yk,y4,y0,yg,y3,y2,yb],[y1,yC,y0,yg,y3,y2,yh],[y1,y4,y0,y1Q,y3,y2,yh],[y1,y4,y0,y3,y3W,y2,y5],[yj,yk,y4,y0,yg,y3,y2],[yA,y0,y6,y3,yd,y2,y5],[yx,y1,y0,y6,yd,y2,y5],[y1,y0,yI,y6,y3,yd,y2],[yN,y1,y0,y6,y3,yd,y2],[y1,y0,y6,yd,y2,y9,y5],[y1,y0,y6,yd,y2,yh],[yD,y1,y0,y6,yd,y2],[y1,y0,y6,y3,yd,y2,y0s],[y15,y1,y0,y6,y3,yd,y2],[y1,yw,y0,yd,y2,y5],[y1,y4,y0,yd,yb,y9,y5],[yy,y1,y4,y0,yd,yb,y5],[y1,y4,y0,yd,y2,yb,yh],[y1,yC,y0,y3,yd,y2,y5],[yj,y1,y4,y0,yd,y2,yh],[yj,yD,y1,y4,y0,yd,y2],[yA,y0,y6,yd,y2,y5],[y1,y0,y1S,y6,yd,y2,y5],[y3X,y1,y0,y6,yd,y2,y5],[y1,y0,yI,y6,yd,y2],[yN,y1,y0,y6,yd,y2],[y1,y0,y6,yd,y2,y1W,y5],[y1v,y1,y0,y6,yd,y2,y5],[y1,y0,y6,yd,y2,y0s],[y15,y1,y0,y6,yd,y2],[yf,y1,y0,y1X,yd,y2,y5],[y1v,yf,y1,y0,yd,y2,y5],[y1,y4,y0,yd,y2z,y5],[y1t,y1,y4,y0,yd,y5],[y1,y4,y0,yd,y2,y2A,y5],[y1,y0,yP,yd,y2,y5],[y1,y4,y0,yd,yb,y1W,y5],[y2B,y1,y4,y0,yd,yb,y5],[y1,y4,y0,yd,y2,yb,y0s],[y1,yC,y0,yd,y2,y5],[yj,y1,y4,y0,y1X,yd,y5],[yj,y1v,y1,y4,y0,yd,y5],[yj,y1,y4,y0,yd,y2,y0s],[yj,y15,y1,y4,y0,yd,y2],[y1,y0,yd,y3Y,y2,y5],[y1R,yc,yA,y0,y6,y3,y2],[y8,yc,yA,y6,y3,y2,y5],[yc,yA,y0,y6,y3,y2,yh],[y00,yc,y1,y6,y3,y2,y5],[yc,y1,y6,y3,y2,yK,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 277 [0x5f5d3f95f1bb9b3b,0xb1d1d1e0db1942f9,0xca5f3e04b4b5e04,0xa6f74f674f04b1e0,0x19fb6f0a6f091b6f,0x4b5c29f0b5c0b5c,0xcb5fec0b00b5c09c,0xbec0b0b19f6d33e,0xec0e0bc6f0b0bec,0xb0b5c5c4b4bec40f,0xb0b5c40f33ecec0,0xc1330b6d0ecd6f0c,0x5c5f6590e15c0b95,0xd10b84f26b5c84f1,0xdbdb330b5c1673fe,0x2e5cf6fbcbce6f5c,0xc0b5c07ff6f5c39f,0xedb31fdb0b5c94f5,0xc94f5c17f1e0b5c0,0x51f0b5cdb0b0b1e5,0xfec0b0b5c5cb20df,0xf6da00df6d5c0bb5,0xb0bec0bec0b0b39,0xbec0b0b49f0b6cf,0x40f0b0b1e5cec40f,0xcf0b0b5c40fc20df,0xd20dfbc0bbc0b0b7,0x616a4f3e1bc5c616,0x15c0b95c13311bc8,0xf3315c5f6559f90e,0x859f5c69f0b95ca0,0x89f73f79f10b69f1,0xe58185c55850b5c1,0xd5f19fe6fabdbab1,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[y8,yc,y1,yI,y6,y3,y2],[yN,y8,yc,y1,y6,y3,y2],[yc,y1,y6,y3,yb,y9,y5],[yq,yc,y1,y6,y3,y2,y5],[yc,y1,y6,y3,y2,yb,yh],[yc,y1,y6,y3,y0b,y2,y5],[yj,yc,y1,y6,y3,y2,yh],[yc,y1,y0,y6,y3,y07,y2],[y1,y0,y0k,y6,y3,y2,y5],[yc,yO,y0,y6,y3,y2,y5],[y1,y0,y0t,y6,y3,y2],[yc,yk,y0,y6,y3,y2],[yc,y1,y0,y0Z,y6,y3,y2],[y2C,y1,y0,y6,y3,y2],[yf,y1,y0,y0k,y3,y2,y5],[y1,y4,y0,y0k,y3,yo,y5],[yB,y1,y4,y0,y0k,y3,y5],[yc,y1,y0,yP,y3,y2,yh],[yc,y1,y4,y0,yM,y2,yh],[y1,y4,yr,y0,y0t,y3,y2],[yc,yk,y4,yr,y0,y3,y2],[y1,y4,y0,y0k,y3,yb,y5],[yq,yc,y1,y4,y0,y2,yh],[y1,y4,y0,y0t,y3,y2,yb],[yc,yk,y4,y0,y3,y2,yb],[yc,y1,yC,y0,y3,y2,yh],[yj,y1,y4,y0,y0t,y3,y2],[yj,yc,yk,y4,y0,y3,y2],[ym,y1,y4,y0,y0k,y3,y5],[ym,y1,y4,y0,y0t,y3,y2],[yc,ym,yk,y4,y0,y3,y2],[yc,yk,y4,y0,y3,y2,y1n],[yc,yk,y10,y4,y0,y3,y2],[yx,y1,y0,y6,y05,y2,y5],[y3Z,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y05,y2,yh],[yy,y1,y4,y0,y05,yb,y5],[y1,y4,y0,y05,y2,yb,yh],[y11,y0,y6,y3,y7,y2,y5],[yx,yi,y0,y6,y7,y2,y5],[yi,y0,y6,y7,y2,y9,y5],[yi,y4,y0,y7,y2,yK,y5],[yi,y4,y0,y7,yb,y9,y5],[yq,yi,y4,y0,y7,y2,y5],[y0G,y4,y0,y7,y2,y9,y5],[y0G,y4,y0,y7,y2,y5],[yv,y11,y0,y6,y3,y2,y5],[yv,y0l,yi,y4,y0,y2,y5],[yi,y1,y0,y04,y6,y3,y2],[y1,y0,y6,y3,y40,y2,y5],[yx,y1,y11,y0,y3,y2,y5],[yi,y0,y6,y0d,y3,y2],[y1,y0G,y0,y6,y3,y2,y5],[yG,yi,y1,y6,y3,y2,y5],[yf,y1,y0G,y0,y3,y2,y5],[yj,y1,y1Y,y4,y0,y3,y5],[y1,y1Y,y4,y0,y3,y9,y5],[yj,yS,yi,y1,y4,y3,y5],[yq,yi,y1,y4,y0,y2,yh],[yt,y1,y0,y6,y3,y2,yl],[yx,y1,y0,y6,y7,y2,yl],[y1,y0,y0e,y6,y3,y2,yl],[y1,y0,y04,y6,y3,y7,y2],[y1,y0,y6,y7,y2,y9,yl]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 212 [0x6f2b4ff5f4be5fa,0x4ba29fc4f0b0bb4f,0xbb5f9f5f0e5f27fa,0xa0b0ea0e0ba0c034,0xcec0c6d006c6d00e,0x37fd5f230dfcc0c0,0xba4bc4f06f0c0c00,0xc091fd5fac6f91f0,0xb0040fec0b4b4b00,0xf131d4f3d13134b4,0xb6f599f0b3d47f99,0x116f5f0c47f0d4f1,0xc5fa9f5b4fe4fa9f,0x3d6b384fe4f0c06f,0x16f3b9c0b0b3d16f,0xf167f57f1c4f73f0,0xf90cc9f87f77f0b9,0xc2f1d1e0a00df3c2,0xf9d9f4b0d9f31303,0x5bb3342f397f910d,0x6c4b1d66fc97f553,0xdb0d9f4b0909c00,0x7f4b07c7c3e02c7c,0xb0bb9b1bb2fc52f9,0xf0a7f20d2f0bab00,0xdbdb2a7f4b00d2]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[yR,y1,y0,y6,y7,y2],[y1,y0,y6,yJ,y7,y2],[yt,y1,y4,y0,yJ,y2],[y1,y4,y0,yJ,y7,y2,yb],[yj,y1,y4,y0,yJ,y7,y2],[yn,y1,y4,y0,y7,yb,y9],[y0Q,y1,y4,y0,y3,y7,y2],[yZ,y0,y6,y3,y7,y2,yu],[y8,yA,y0,y6,y7,y2,y5],[y1,y0,y6,y7,y2,yK,y5],[y8,yt,y1,y6,y7,y2,y5],[y8,y1,y0,yI,y6,y7,y2],[yN,y8,y1,y0,y6,y7,y2],[y8,y1,y0,y6,y7,y2,yu],[yH,y8,y1,y0,y6,y7,y2],[y1,yz,y0,y6,y3,y2,yu],[yH,y1,yz,y0,y6,y3,y2],[y1,yz,y6,y3,y2,yb,y5],[y1,yz,y0,yI,y6,y3,y2],[yN,y1,yz,y0,y6,y3,y2],[yt,y1,y0,y6,y3,y2,yu],[yj,yt,y1,y6,y3,y2,y5],[y1,y0,y6,y7,yb,y9,y5],[yq,y1,y0,y6,y7,y2,y5],[y1,y0,y6,y3,y1o,y2,y5],[y1,y0,y6,y3,y2D,y2,y5],[yx,y1,y0,y0e,y7,y2,y5],[yx,y1,y0,y6,y7,y2,yu],[y1,y0,y0e,y6,y3,y2,yu],[y1,y0,y0e,y6,y3,y2,y41],[y1,y0,y0e,yI,y3,y2],[y1,y0,y6,y3,y1i,y2],[y0m,y0,y6,y7,y2,y9,y5],[yO,y0,y6,y7,y2,y9,y5],[y0g,y1,y0,y6,y7,y9,y5],[y1,y0,y6,y7,y2,y9,yu],[yk,y0,y6,y3,y7,y2],[y1,y0,yU,y6,y3,y7,y2],[y1,y0,yU,y3,y7,y2],[y08,y0,y6,y3,y7,y2],[yf,y2E,y1,y0,y3,y2,y5],[yf,y1,y1Z,y0,y3,y2,y5],[yf,ym,y1,y0,y7,y9,y5],[y8,y1,y4,y0,y1I,y2,y5],[y42,y1,y4,y0,y3,y2,y5],[yS,y1,y4,y0,y7,y9,y5],[y1,y4,yp,y0,y7,yo,y5],[yB,y1,y4,yp,y0,y7,y5],[y1,y16,y0,yd,y2,y5],[y8,yt,y1,y4,y0,y2,yu],[y1,y0,y17,y3,y2,yu],[y43,y1,y4,y0,y3,y2],[y1,y0,y17,y3,y2,y2F],[y2G,y2H,y1,y0,y3,y2,y5],[y1,y4,y0,y2v,y7,y2,y5],[yt,y1,y4,y0,y2,y9,yu],[yt,yk,y4,y0,y3,y2],[y1,y4,y0,yd,y2,y2I],[y1,y4,y0,y2J,yd,y2],[y1,y4,y0,y7,yM,yb,y5],[y0w,y1,y4,y0,y3,y7,y5],[y1,y4,yr,y0,y3,y1o,y5],[yH,y1,y4,y0,y7,yb,y9],[yj,y1,y4,y1Z,y0,y3,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 330 [0xf040fec04bd2fec0,0xc0c00c0206d2e040,0x1e0200c202280e00,0x5159c550c1e050c,0x2500205050800c0e,0x2f40fb7f3d420015,0x1fdbaf4f3a3f35ce,0xb10f32f0b10f05ff,0xacdc7ff4fd0f14f0,0xb30dfd7f8013fec,0xcb30df0b0e02001b,0xfec902f4be9ff4f0,0xb00bec00b02eb24,0xf3f0f3f2e7f3dd2f,0x1d22001b0f3f1e0,0xe205f4b4e02033f,0xcf9f2204b22001b0,0x3d0e02226fd0f6de,0xc0d0f0c000c00c0,0xb7f00cd0f00c3d0c,0xf3fe7f4b00d2f0,0x1e054f00b7f096f2,0xf4be9f00d7fc7f4b,0xb26f091f200f3f0a,0x22cd4b4e020eb024,0xe00b00b00e2040f,0xe10b0b90b133a21,0xc0053e0f4ff0f66,0xe503005508005580,0x5f0f58cf568cf90,0xc0c0b0c5000c0c,0xf0cf0f0c0c00c0c,0xe5110b0b550b50cf,0x441af55bc5c55bc0,88190754]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[yj,y1,y0,y3,y7,y0r,y5],[y2x,y1,y4,y0,y3,y7,y2],[y20,y4,y0,y7,y2,y9,y5],[yG,y0m,y4,y0,y7,y2,y5],[y12,y4,y0,y7,y2,y9,y5],[yO,y4,yp,y0,y7,y2,y5],[y1,y4,yp,y0,y0u,y7,y5],[y0g,y1,y4,yp,y0,y7,y5],[y1,y4,yp,y0,y7,y2,yu],[yH,y1,y4,yp,y0,y7,y2],[y1,y0,y7,y0r,y9,y5],[y1,y4,y0,y7,y0M,y9,y5],[y1,y4,y0,y0u,y9,yu],[y1m,y1,y0,y3,y7,y2,y5],[y1,y0,y3,y0r,y2,yu],[y1,y4,y0,y3,y0M,y2,yu],[y2K,y1,y4,y0,y3,y2,yu],[y44,y1,y4,y0,y3,y2],[y45,y1,y0,y6,y3,y2,y5],[y46,y1,y4,y0,y3,y2,y5],[y0l,y1,y4,y0n,y0,y2,y5],[y1,y0,y6,y47,y3,y2],[yv,y1,y0,y6,y07,y2],[y1p,y1,y0,y3,y2w,y2,y5],[y1p,y1,y0,y3,y2,yh],[y00,y1,y18,y0,y3,y5],[y1,y48,y0,y3,y2,y5],[y00,y1,y4,y0,yT,y5],[yf,y21,y1,y0,yT,y2,y5],[y1,y22,y0,y3,y49,y2,y5],[y1,y22,y0,y3,ye,y2,y5],[yQ,y1,y0,y6,y3,y2,yl],[y0R,y1,y0,y6,ye,y2,y5],[y1,y0,y6,y3,y19,y2,y5],[y8,yQ,y1,y6,y3,y2,y5],[y1,y0,y6,y3,y23,y2,y5],[yQ,y1,y0,y6,y3,y2,yh],[y0R,y1,y0,y6,y2,yh],[y1,y4,y0,y19,ye,y2,y5],[y1,yw,y0,y3,y19,y2,y5],[y1,y0,y0S,y6,y3,y2,yh],[y1,y4,y0,y2L,y2,yh],[y1,y0,y6,y3,y2,y2M],[y8,yf,y1,y0h,y3,y2,y5],[y1w,y1,y4,y0,y0h,y2,yh],[y1w,y1,y4,y0,y2,yh],[yf,y2N,y1,y0,y3,y2,y5],[yA,y1,y0,y04,y3,y2],[yx,y1,y0,y6,ye,y2,yl],[y1,y0,y04,y6,y3,ye,y2],[y8,y1,y0,y04,y6,y3,y2],[y0o,y0,y6,y3,y2,yl],[y1,y0,y6,y3,y2,y2O],[y0N,y1,y0,y6,y3,y2],[y1,y0,y04,y6,y3,y1q,y2],[y1,y0,y6,y3,y1q,y2],[y0N,y1,y0,y04,y6,y3,y2],[yO,y0,y6,y3,y2,yl],[yG,y1,y0,y6,y3,y2,yl],[y2P,yR,y1,y0,y6,y3,y2],[y2Q,yR,y1,y0,y6,y3,y2],[y0N,yR,y1,y0,y6,y3,y2],[y1,y0,y4a,y6,y3,y2],[yR,y1,y0,yP,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 340 [0x5636420012d30df1,0x3af62af46353f9f5,0xe5415f5583f515f,0x12af36f25510e5fc,0xaf3af20e5f7f1515,0xf7f52fc215156564,0x1515115f54af1155,0x2152e052231df36f,0xf7f15d30df1231df,0x204af502550e00e5,0x541021e055100c00,0x4bdb4bdb204b1d05,0xaa4b0acac0bdb1e0,0xa53f001d53f1d53f,0x1d53f1d53f53f1d2,0x29cfcbacac00a00a,0x5dc1f7c1facf9cf2,0xb9b0e188a4f0e122,0x11cb8da4f3e1dd2d,0x2f2fcb05d2cb5dfc,0x33b14b1d1e0a008b,0xb0a3da9c9c0c0e03,5008942811880340,0xdb00eb54f00db0db,0x21b25f00dbdb0db0,0x4b007c5e05af54f,0xb4b00ebeb0e7b6b0,0x1e54f25fd2f246f4,0x21b25f46f25febeb,0xf25f254f0053f53f,0xe201b1b0e254f25a,0x3e046f4b2246fac0,0x1b8c1b10f4b0081f,0xbac10f4b4b004b4b,0x1eb1124b4b01bac4,15481614]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[y0w,y1,y4,y0,y3,yl],[yR,y1,y4b,y0,y3,y2],[y1,y0,y6,yJ,ye,y2],[y1,y0,y6,y3,yJ,y2R,y2],[y2S,y1,y0,y6,y3,yJ,y2],[yj,y1,y4,y0,yJ,ye,y2],[yq,y1,y4,y0,yJ,y2],[y1,y4,y0,y0b,yJ,y2],[y1,y4,y0,y3,y2T,y2],[y1,y4,y4c,y0,y3,yJ,y2],[y4d,y1,y4,y0,y3,yJ,y2],[yn,yX,y0,y6,y3,y2],[y0Q,y1,y4,y0,y3,ye,y2],[y4e,y1,y4,y0,y3,y2],[yn,yX,yw,y0,y3,y2],[yn,yX,y4,y0,y3,y2,yb],[yn,yV,yw,y0,y3,y2],[y4f,y1,y4,y0,y3,y2],[y0Q,y1,y4,y0,y3,yb],[y0Q,y1,y4,y0,y3,y2T,y2],[y1U,y1,y4,y0,y3,y2],[y1,y0,y6,y3,y1r,y2,y4g],[y4h,y1,y0,y6,y3,y2],[yZ,y1,y0,y0Z,y3,y2],[y1,y0,y6,y2U,y2,yh],[y1M,y1,y0,y6,y3,y2],[yx,y0p,y1,y0,y6,y2,y5],[y1,y0,y6,y0d,y3,ye,y2],[y1,y0,y4i,y3,y2,y5],[y8,y1,y0,y6,y0d,y3,y2],[y8,y1,y0,y6,y07,y2],[y4j,y1,y0,y3,y2,yb,y5],[yq,y1,y0,y6,y2,yh],[yk,y1,y0,y6,y3,y2,yb],[y1,y0,y6,y3,y2,y2V],[yj,yk,y1,y0,y6,y3,y2],[y1,y4k,y0,y6,y0d,y3,y2],[y4l,y1,y0,y6,y0d,y3,y2],[y2s,y1,y0,y6,y3,y2],[y0E,y1,y0,y6,y3,y2],[y1,y0,y6,y3,y07,y4m,y2],[y1,y1a,y6,y3,y2,y9,y5],[y12,y1,y6,y3,y2,y9,y5],[y1,y1a,y6,y3,y2,y5],[yk,y1,y0,y0v,y6,y3,y2],[yk,y1,y0v,y6,y3,y2],[yk,y0O,y1,y0,y6,y3,y2],[yk,y0O,y1,y6,y3,y2],[y1j,y1,y0,y6,y3,y2],[yk,y1,y0,y6,y3,y2,y1n],[y1,y0,y6,y2t,y3,y2],[y2W,y1,y08,y0,y6,y3,y2],[y2X,y1,y08,y0,y6,y3,y2],[yf,y0w,y1,y0,y3,y5],[y4n,y1,y4,y0,y2,y5],[yS,y1,y4,y0,y4o,y3,y5],[yS,y1,y4,yp,y0,y3,y5],[y4p,y1,y4,yp,y0,y3,y5],[y1,y4q,y4,y0,y3,y2,y5],[yq,y0p,y1,y4,y0,y2,y5],[y4r,y1,y4,y0,y3,y5],[yV,y1,y2Y,yw,y0,y3,y2],[y2Z,yV,y1,yw,y0,y3,y2],[y8,y1,yw,y4s,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 448 [0x54f11244c40df722,0x8d40df0ec4b0e1,0x220a0c2880c0c1ea,0x83fa8a89c0c4b9ba,0xb9b410c100121200,0x140c11421cb8d00c,0xe1414cb8d0010c00,0x2e0110c19c0c1020,0xdf8d114e04be40df,0x11cb4b4b11818f40,0xc12f0c0ccbcb1100,0x9b42b1140019c0c0,0x1e288449b49b9b2b,0x419bcb9b43e10011,0xa6c0aa0c00ec6af1,0x1f91f9c9caa6d1d0,0x1d00b1b1b91f0ba9,0x1d091f1d91feb91f,0x1e0291f91f1d091f,0x4e02a4bc2f1dacac,0xa0e0d5f2e02a06c,0x32b0dbb2f981f3d0,0xeb9b9beb33099beb,0xa53f53f05f62fa33,0x5fe5f63f9b9ba02e,0x3fa029b9b1ea7af0,0xf0e9bbb56febb4fd,0x36ba9c30056f0c06,0xdbc4f30f6d0008f0,0xc0e04bb31dfdb1e0,0xe04bac4b64f004ba,0xe02a06c2e0acac1,0x3da7afa00a0e027f,0x8f9f9ba81f81f3d,0xc035f04b4b084b2e,0x35f0e0bcf0c0c0c,0xa0cc0350df00a3d,0xdf000c035fccfa0,0xdf00a6c0e035f023,0x220e06c00a0e0230,0x3f003d3d0037fa5f,0x22001b023e0200e,0xdf328240f8af04b,0xfbc5c616811338c4,0x11338120f20f9c20,0x50df1218fcb5ca4b,4117]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[y8,y1,yw,y0,y07,y2],[yk,y1,y0,yP,y3,y2],[y1,y4,y0,yM,yb,yh],[yk,y1,y4,y0,yM,y2],[y0w,y0o,y1,y4,y0,y3,y5],[y0w,y1,y4,y0,y3,yh],[yk,y1,y4,yr,y0,y3,yb],[yq,yk,y1,y4,y0,y2],[yk,y10,y1,y4,y0,y3,yb],[yk,y4t,y1,y4,y0,y3,y2],[y1,yC,y0,y0f,y2,y5],[y1,y24,y0,y0f,y2,y5],[y1,y4,y0,y0f,y2,y1b],[y25,y0T,y4,y0,y3,y2],[y1,y4,y0,y0f,y2,y26],[yj,y1,y4,y0,y0u,y0f,y5],[yj,y4u,y1,y4,y0,y0f,y2],[y25,y1,yC,y0,y3,y2],[yk,y1,yC,y0,y3,y2],[yj,ym,yk,y1,y4,y0,y3],[yk,y13,y1,y4,y0,y3,y2],[y13,y1,y4,y0,y3,y2],[y0m,y1,y4,y0,y4v,y3,y5],[yG,y20,y1,y4,y3,y2,y5],[y1,y4,yp,y1a,y3,y2,y5],[yG,y12,y1,y4,y3,y2,y5],[y0O,y1,y4,y0,y0v,y3,y2],[y10,y1,y4,y0,y0v,y3,y2],[y14,yk,y1,y4,y0,y0v,y2],[y14,yk,y1,y4,y0,y2],[yk,y0O,y1,y30,y0,y3,y2],[yk,y1,y30,y0,y3,y2],[yk,y1,y1O,y0,y3,y2],[yk,y1,y4,y0,y1P,y3,y2],[y2u,yk,y1,y4,y0,y3,y2],[yk,y1,y4,y0,y1l,y2],[y1,y08,y4,y0,y1T,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 139) (nx := stop_x_5) (decHints stop_P 231 [0x9b9af2e1a1a118f1,0x1d4f3b113d3b3e1a,0x4311223328f400c1,0xfdcf81f1147f3b11,0x750df343b28f3b81,0x1138f28f20e338f4,0xc48f45f56fe4f74f,0x5ca0f3a0f3303d49,0xecdd434335c4cbec,0xb2b0e133cb4cb4cb,0x2b42b442e1414cb2,0xf11dd5c5c434332b,0xb4cb5c158faaf103,0xfa6f0e26b00446b6,0x68f38f00c3d3d16,0x8f1baf140078f0c5,0x68f4950df4950df0,0x350df435f00c0811,0x611caf6ccf0b160c,0x3e0230df00bbcf0b,0xe00ca0230df00a6c,0x3d10b9f003d013d1,0x3d50403d77fdaf,0xf0ea81fc9f61187f,0xcbc8af3e19ca3b48,60155]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6)))
def stop_x_6 := toC16 stop_d_6
set_option maxHeartbeats 0 in
theorem stop_n_6 : 421 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[y1,y4,y0,y3,y4w,y2,y5],[y27,y1,y4,y0,y3,y31,y2,y5],[y1,y4,y0,y3,y31,y2,y5],[y4x,y1,y4,y0,y3,y2,y5],[y8,y27,y1,y4,y0,y3,y2,y5],[y1,y4,y2p,y0,y3,y2,y5],[y8,y1,y4,y32,y0,y3,y2,y5],[y1,y4,y32,y0,y3,y2,y5],[y4y,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y4z,y2,y5],[y8,y1,y4,y0,y33,y2,y5],[y1,y0q,y0,y3,ye,y2,y5],[y8,y1,y0q,y0,y3,y2,y5],[y1,y0q,y0,y3,y2,yh],[y1,y4,y0,y6,y3,yW,y2,y5],[y1,y0,y6,y3,yW,y2,y5],[yf,y1,y0,y3,yW,y2,y5],[y1,y4,y0,y3,yW,y2,yo,y5],[y1,y4,y0,y3,yW,y2,yb,y5],[y1,y4,y0,yW,y2,y9,y5],[y1,y4,y0,y3,yW,y2,y4A],[y4B,y1,y4,y0,y3,yW,y2],[y1,y0,y6,y3,y2,y28,y5],[y1,y4,yr,y0,y3,y28,y5],[ya,y0,yg,y6,y3,y2,y5],[yf,ya,y0,yg,y3,y2,y5],[ya,y4,y0,y3,y0x,y2,y5],[y0y,ya,y4,y0,y3,y2,y5],[ya,y4,y0,yg,y3,y2,y9,y5],[yy,ya,y4,y0,yg,y3,y2,y5],[ya,y4,y0,yg,y3,y2,yh],[yD,ya,y4,y0,yg,y3,y2],[ya,y4,y0,y6,y3,y7,y2,y5],[ya,y0,y6,y3,y7,y2,y5],[yf,ya,y0,y3,y7,y2,y5],[ya,y4,y0,y3,y7,y2,yo,y5],[yB,ya,y4,y0,y3,y7,y2,y5],[y8,ya,y4,y0,y7,y2,y5],[yt,ya,y4,y0,y3,y2,y5],[ya,y4,y0,y3,y7,y2,yb,y5],[ym,ya,y4,y0,y3,y7,y2,y5],[ya,y4,y0,y7,y2,y9,y5],[ya,y4,y0,y3,y7,y2,yu],[yH,ya,y4,y0,y3,y7,y2],[ya,y1,y4,y6,y3,ye,y2,y5],[y8,ya,y1,y4,y6,y3,y2,y5],[yx,ya,y1,y4,y0,y3,y2,y5],[y0I,y1,y0,y6,y3,y2,y5],[y0I,y1,y0,y3,y2,y5],[ya,y1,y6,y3,ye,y2,y5],[y8,ya,y1,y6,y3,y2,y5],[ya,y1,y0,y6,y3,y2,yb,y5],[ya,y1,y6,y3,y2,yb,y5],[yj,ya,y1,y6,y3,y2,y5],[yx,ya,y1,y0,y6,y3,y2,y5],[ya,y1,y0,yI,y6,y3,y2],[yN,ya,y1,y0,y6,y3,y2],[ya,y1,y0,y6,y3,y2,y9,y5],[ya,y1,y0,y6,y3,y2,yh],[yD,ya,y1,y0,y6,y3,y2],[yf,ya,y1,y0,y3,y2,yb,y5],[yf,ym,ya,y1,y0,y3,y2,y5],[yf,ya,y1,y0,y3,y2,y9,y5],[yy,yf,ya,y1,y0,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1363 [0x9013501033610905,0x9b9160b01105e190,0xb9b610509610b20,0x90961e150101010b,0x901103e10b1e10,0x6101103e16105205,0x609059b30261e188,0x1911909903350206,0x610dd9b330110138,0xb5020dd01e605096,0x11990099b9bdd9b9,0x2e066011019b9b19,0x5e01e10095292e01,0x3132e034e018109b,0x1551e01e10100959,0x190e10b5110e5112,0x505115815bc9bbc,0xe5353302339811f,0x35005034b02382e3,0x39b0e355afd30929,0x5399b2b32b034b02,0x5355b5fd52533533,0x5b5b55b5b5255b2e,0x1e253d2530bfd923,0xb32373533524b26c,0xd6c24b2e25756c34,0xb1ed9090153020f,0x3fd33c3c0e93ec30,0x65f909309f39090e,0x23eb1e3f1f33a3f,0x3fd3fd20331b0b3,0xb0803cb3fdfd30fd,0x1e3cb0e303033adc,72113716563289035,0x532f1ed00b1515cb,0x1fdc155912419151,0x151513132f1cbcbf,0x5115337e50e15215,0x154d15510e511515,0x50b515b515501515,72432531851464718,0xdb00edb1515510e5,0xb2020e3ab8babeb0,0xb9abebabab2020ea,0xb0b033abebeb9e,0x1342e3221e3ab455,0xe30e031f31f30033,0x880e34b80e300db0,0xcf031e03000f3033,0xf030e0303300303e,0xe03030533030366,0xdf7e300330050e3,0xf63003372f14f316,0x335533ed60e3360d,0x20df030e03300300,0x2f513f00300503c,0x300339393932e060,0x34b392f300333f1e,0x34fdb3b3f86f96f3,0x460df30a2f23f0e3,0x330330302e33e030,0x600542f0e03344f0,0xe533593585f5c3f,0xf331c3e375f5b533,0x343f53353333f313,0x55b550090952fb2f,0x3b0e53553355003e,0xd3f63f562f43f92f,0xcdc66dcdce3f564f,0xdc95f55bdc5dcdc1,0x2f85f42f44f34fdc,0x574fa5f1e533e3f6,0x3fa6f0502e50e00e,0x5a5f0550b2f52e02,0x5b50b6f51e054d05,0xf050c50c50e051e0,0x4f055052f50a2ff0,0x3909513fa0900a57,0x36e002fa191a260,0x20020ab09029f93,0x1e03c3e080e01b0e,0xfab300ababfcfb5f,0xb1f0ab1e01eab3c6,0x3c03fe094e0b1f0,0xab3faf2e38e03c2e,0xb1f00ab3d6f31e0,0x3303e399b5f3934e,0xe0df3660df660df0,0x373f1e384fc5f03d,0x3fd330039093934b,0x39fcf39334b3e6f3,0x2b2b3333f32b3393,0x2eb7cfaf3339ff6f,0xc88f22ab88f7b838,0x8f0088f92fab88f7,0xfab07fabab01eab8,0x4b4b33ab17f94f73,0x3ab33000f0330233,0xb37b0e36c4b3ab0e,0xe32eab2b1e320e3a,0x9fc6f6cab039090,0xdbdbde0df96f28c9,0xdbdbb30dfabdb0e0,0xbdbadb65fdb0e020,0x6cfabdb0db802dba,0xf00ababdb86fdbdb,0xeab49f1eabf6fc5,0xcab21b6c0b2ab20b,0x51f6cabdbab4b4b6,0x4bb1fab51f4b4b7b,0x4b2abab24b51fa3f,0xab6c51fb3f4b51f8,0xf1fd6fabab39f84f,0x4f2eb7cf3eb32eb9,0xb1f0e393373f07f3,0xb3323eb39339b1f,0xd6d2e36d59fa331b,0x69f34b317f33fd36,0x323079f34b0ab36c,0x9330eab34b40f40f,0x33023ab393392e0,0xab860df3ab330033,0xfef0df7c845f89f,0xcb378bacba60df2b,0xc328b344facbd5f3,181086391]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[y1V,y1,y4,y0,y3,y2,y5],[y34,ya,y4,y0,y3,y2,y5],[yj,ya,y1,y4,y0,y3,yo,y5],[yS,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,yo,y9,y5],[y0l,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y29,y3,y2,y5],[ya,y1,y4,y0,y3,y0H,y2,y5],[yj,yB,ya,y1,y4,y0,y3,y5],[yB,ya,y1,y4,y0,y3,y9,y5],[ya,y1,y4,y3,ye,y2,yb,y5],[ya,y1,y4,y0,y3,y2,y06,y5],[ya,y1,yw,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,yK,y5],[y8,ya,y1,y4,y3,y2,yb,y5],[ya,y1,y0,yP,y3,y2,y5],[y1s,y1,y4,y0,y3,y2,yb,y5],[y1s,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,yb,y9,y5],[yy,ya,y1,y4,y0,y3,yb,y5],[yq,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,yb,yh],[yD,ya,y1,y4,y0,y3,y2,yb],[ya,y1,yC,y0,y3,y2,y5],[y1,y0F,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y01,y2,y5],[ym,ya,y1,y4,y0,y3,y9,y5],[ym,ya,y1,y4,y0,y3,y2,yh],[y0P,y1,y4,y0,y3,y2,y9,y5],[y0P,y1,y4,y0,y3,y2,y5],[yG,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y1h,y3,y2,y5],[y0Y,y1,y4,y0,y3,y2],[y2y,y1,y4,y0,y3,y2],[y1,y0,yg,y6,y3,y2,yl],[y1,y4,y0,yg,y3,y2,yb,yl],[yn,y1,y0,yg,y6,y3,y2],[y0C,yn,y1,y4,y0,y3,y2],[y0y,y1,y4,y0,y6,y3,y2,y5],[yx,y1,y4,y0,yg,y3,y2,y5],[yZ,y0,yg,y6,y3,y2,y5],[yA,y0,yg,y6,y3,y2,y5],[y1,y0,y6,y3,y0x,y2,y5],[y0y,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y2,y35,y5],[y0C,y1,y0,y6,y3,y2,y5],[yx,y1,y0,yg,y6,y3,y2,y5],[y1,y0,yg,yI,y6,y3,y2],[yN,y1,y0,yg,y6,y3,y2],[y1,y0,yg,y6,y3,y2,y9,y5],[y1,y0,yg,y6,y3,y2,yh],[yD,y1,y0,yg,y6,y3,y2],[y1,y0,yg,y6,y3,y2,y5],[y0y,yf,y1,y0,y3,y2,y5],[yf,y1,y0,yg,y3,y2,y9,y5],[yy,yf,y1,y0,yg,y3,y2,y5],[y0y,y1,y4,y0,y3,y2,yo,y5],[y1,y4,y0,y4C,y3,y2,y5],[y1,y4,y0,yg,y3,yo,y9,y5],[y0l,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,y0H,y2,y5],[yB,y1,y4,y0,yg,y3,y9,y5],[y0y,y1,y4,y0,ye,y2,y5],[y00,y1,y4,y0,yg,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1168 [0x2001ab20004f5005,0xf100ab5001911902,0x4f04fab00b1c60d,0xc60dfabc60dfabab,0x60dfabf5fe5f2eab,0x20ab0e060880abc,0x60ab06abab661e,0x57cab26be5f26b2,0xf2acba2ab248b20e,0x5513d5042fa4f5,0xbbb2d60dfa11aa26,0x515a1a200ab245f3,0x6b6b228b0c3fa13d,0x585fa1a1a218bab2,0x9339373f81b4fbb8,0x3ab19119330ab00e,0xf2e34b2a318c1331,0xb9b0e30eab03ab12,0xf75f9b119bb5bb1b,0x21e37b343fabbbe6,0x313ab131130ab032,0x2b2e33b223130f13,0xc0133abab3ab03ab,0x1901200220500537,0xd3b83b0110500191,0xb06f3389f7c3b3b9,0x6fbb32fbb77c3b3,0x243bbb2507f62f74,0xb1bb1bb9b91bb5ab,0x43bbb7c4f94f63f9,0xcbb224c4f517f27f,0x30ab0322337b3ab7,0x22336bab3323ab4e,0x1e303aba0f2e3a0f,0xbd1fd1fd3f880505,0x5b0911901200220a,0xf33ef0dfab011005,0x1941cb2abd4fab37,0x1418b237f64f2145,0x1999f18b2d4fe3f2,0x100220500595f591,0x4f01105991911908,0xf7cf0edc070dfdc1,0x847f070df070dfd5,0xa5ab243bbb2848b,0x9c539ca31e9c509c,0x9c5a5a9ca9c509ca,0x655a5a5535b5ed65,0x9c9c53a9c59fa365,0x327f35335a9ca9c5,0x66051e05a5a599f,0xe01e65660b650063,0x50506560505051,0xab0506032c079fab,0x6565ab3435335ab0,0xdb0e02b1e03c2b0,0x204b04b0db01b2e,0x5b9d4b00a9f2e0eb,0x8004b87e0505b470,0xb080e0db04b081e0,0xb002b020c4b00c0d,0x60c253b29e098f03,0x80e02b0e061e00c6,0x2b9c5210220663b,0x3db916050014b10e,0xbdb82b0031f31f00,0xf88222b80db20e0d,0xb008091e030e08e4,0xb0e1f8024b023e07,0x984b4e08003004b4,0xb04b4b02001b84b0,0x92e016feb0022004,0xaec28c994b9900,0xb34b00b0b02eb4b2,0xb8004b4b004b2b34,0x1b07b5e00e4b1d4,0xeb04b4b9094b020,0x26b3db83db00db2e,0xeb0e09ebeb930fdb,0x2b2b20eb0b1b0b,0x4bebe1f1e8002beb,0x84b03d008cebeb4b,0xb084e0db083e0809,0x4b00e1f0201d0a0d,0x20b20b00e1f801d,0xb7b4b81e4b80e4b0,0x4b21e4b0b221b004,0xd0eb02b82b02b2eb,0x4b4be4f0e36d36,0xb221b006d957f4b,0xb0ba2eb4b294b4b9,0x304b04b6e04b1da0,0xb0902080e09081e0,0xe081e0300eb0294,0x294b090db01b0e09,0x8836e04b4b3e0eb0,0x4b4e02cb10f2003,0x2b02b010f882e030,0x12142028b0020cb0,0x80e084e080010166,0x5e09119535b30e02,4581113620295903,0xe1b9f0103d1a603d,0x8611001339900191,4468402827624]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[y1,yw,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,y2,yK,y5],[y8,y1,y4,y0,y0x,y2,y5],[y1,y0,yg,yP,y3,y2,y5],[y4D,y1,y4,y0,y3,y2,y5],[y1,y4,y0,yg,y3,yM,y2,y5],[y0y,y1,y4,y0,y3,y2,yb,y5],[y1,y4,y0,yg,y3,yb,y9,y5],[yy,y1,y4,y0,yg,y3,yb,y5],[yq,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,y2,yb,yh],[y1,yC,y0,yg,y3,y2,y5],[y1,y4,y0,y1Q,y3,y2,y5],[y1,y4,y0,yg,y3,y0b,y2,y5],[yj,y1,y4,y0,y3,y0x,y2,y5],[yj,y1,y4,y0,yg,y3,y2,yh],[yj,yD,y1,y4,y0,yg,y3,y2],[y1,y4,y0,yg,y3,y01,y2,y5],[y0C,ym,y1,y4,y0,y3,y5],[ym,y1,y4,y0,yg,y3,y9,y5],[y1t,y1,y4,y0,y3,y5],[y1,y0,yg,y4E,y3,y2,y5],[yQ,y1,y4,y0,y3,y2,y5],[y0m,y4,y0,yg,y3,y2,y9,y5],[y1,y4,y0,y1u,y3,y2,y9,y5],[y1,y4,y0,y1u,y3,y2,y5],[yk,y4,y0,yg,y3,y2],[y1,y4,y0,y6,y3,yd,y2,y5],[y1,y0,y6,y3,yd,y2,y5],[yf,y1,y0,y3,yd,y2,y5],[yL,y1,y4,y0,y3,yd,y2,y5],[y1,y4,y0,yd,yY,y2,y5],[y1,y4,y0,y3,yd,y2,yo,y5],[y1,y4,y0,yd,ye,y2,y5],[y8,y1,y4,y0,yd,y2,y5],[y1,y4,y0,y3,yd,y2,yb,y5],[yj,y1,y4,y0,y3,yd,y2,y5],[y1,y4,y0,yd,y2,y9,y5],[yy,y1,y4,y0,yd,y2,y5],[y1,y4,y0,yd,y2,yh],[yD,y1,y4,y0,yd,y2],[y1,y4,y0,y3,yd,y2,y0s],[y15,y1,y4,y0,y3,yd,y2],[y1,y4,y0,y6,yd,y2,y5],[y1,y0,y6,yd,y2,y5],[yf,y1,y0,yd,y2,y5],[yL,y1,y4,y0,yd,y2,y5],[y1,y4,y0,yd,y4F,y2,y5],[y4G,y1,y4,y0,yd,y2,y5],[y1,y4,y0,yd,y2,yo,y5],[yB,y1,y4,y0,yd,y2,y5],[y1,y4,y0,yd,y0x,y2,y5],[yt,y1,y4,y0,yd,y2,y5],[y1,y4,yr,y0,yd,y2,y5],[y1,y4,y0,yd,y2,yb,y5],[yj,y1,y4,y0,yd,y2,y5],[ym,y1,y4,y0,yd,y2,y5],[y1,y4,y0,y1X,yd,y2,y5],[y1,y4,y0,yd,y2,y1W,y5],[y1v,y1,y4,y0,yd,y2,y5],[y2B,y1,y4,y0,yd,y2,y5],[y1,y4,y0,yd,y2,y0s],[y15,y1,y4,y0,yd,y2],[y1,y0,y6,y3,y2,y2a,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1819 [0x28004b4b0e34b34b,0x4b191194b94b1d2a,0x501414b4ba11a1eb,0x86110e30b1160e10,0x3b0e33b33b0e18bc,0x1133b228003b7b3b,0x3b3b8211213b3b13,0x1191903022050058,0x3b10b13b010059,0x3b83b82b2b3b3b33,0x23b91031303e1f3b,0x42642b2b02b65614,0x87f05b77fbb15001,0x83a0f77f60505b47,0x7b26b26b0082b0e3,0x26b6b2248232b838,0x7b7b2b0505338c9f,0xb893017b7b20202b,0x9f0110055b091197,0x97f08069103137bd,0x2f1d6d9f0c9f4201,0x3b01053b17b0806d,0xb3b8003b3b0e133b,0x12b83b883b3b6683,0x5fe06002e18145e0,0x63e061168e016f0,0xd0200e807b3e081e,0x3b3b3e03b010103,0x5e0155b191196e09,0x560110067b7b07b,0x67f20202b2b1e605,0x91192b2b515b3b9f,0x8fe01e601100990,0xf3b1e60f0fde057f,0xe62e061e03bd2f87,0x9202090b5c90b651,0xb5c0b1ed0105911,0xe9ec3c9a7f3c330,0x992b890b0b3c3c93,0xf28c0a9b7f5c0e90,0xc905f9ec9f4f811d,0x7f5c99b11df0b995,0xb0bd11df02ebeb2c,0xe0b90e0b20d7f0b1,0xbbc5d330e0b00b01,0xb82bad0b0305dbcc,0xfcb470df8803038c,0x1f0bcb2e0bcb470d,0xcb1e0b028bcb26,0xb5c0b910991199,0x500b5c5c1651588,94857445402286485,0x5c0b19195ccb0ae1,0x15331ed00b151524,0x10b0e8166f16515b,0x59e1512e951995c1,0xb11f11df5c11516,0x2b2b191337e1990b,0xe7fe9f65115819cb,0x241505248f3f1919,0xed1911991190bf9f,0xfdc26b4226f421df,0xdf16515b1591160d,0xb1cbcb05fdc1670,0x5158112b1e9f5c11,0x651e1991e1512151,0xe152b1810b15c151,0x172f72f1e1995b51,0x5151e7f15ccb5c5c,0xf6565b50b50b50e1,0x10b5156590e5360d,0xb770df0b5b0b50b,0x151150e0bb11df0b,0x151190b110b10b0b,0x50b110b1421dff3f,0xe104d150b10b5151,0x610b16154d14d651,0x1e1654d10b0b1561,0xc20df6564d50b565,0xbc7f5c0b156590e5,0x10b5c151155c61f0,0x651515126f815119,0x150bd11dff0f18e5,0x5115511511511551,94946491882361118,0x2e5ed50b515b5155,0x50105115cbd7f050,0x151510e501055115,0xc531f80bdb5c0b15,0xb5c0becf5c6565b5,0xc0b5c0b5c0b5c2e0,0x1153e0b5c0b5c0b5,0xb161f0b5c15c5c15,0xfdb83cdb5c0e0b10,0xf3cdb5c3cdb31f31,0xcdb3cdb9ec3cdb0a,0xe0b3c5c0b3c0bdb5,0xb5c5c2b85c82b890,0xc8cf5c721df5c0b0,0xc1af0b0b921df3e5,0xf0b5c5c3af2af5c5,0xb0b5ce21df5c0b15,0xd5dbe0b3c5e0b5c0,0xcbbc5decfbc0bbca,0xad2e0bbc5dbc5dbc,0xe0b82b82b8cbbc2b,0xf2e0bcbf7fcb36f1,0x3c0b5c56651e0b61,0xb15c5c151190b0b,0xb5c0b5c0b330b11,0xb5c5c16515885c0e,0xe18118110e5150b0,0xc0e585bc91559559,0x561f0b550b155155,0xb50b550b5c5580e,0xb6565880b5c550b,0xe10b10b110b5c5c,0xccb85c5c885c0b0b,0xb5c0b0b5c0b15155,0x51650b0b10b161f0,0x883e1511581810b1,0xe18110b110b5c5c1,0x10bbc86166f16681,0x14af3e10e5156bc1,0x91c0e52e1231df0e,0xf599150b55c55b55,0x61fbc550b155159c,0x561e5859885580e5,0x10b5af15c15c1331,0x1192b115c2b5c10b,0x565b85884e183e15,0x5c0b0e89d870df86,0x6af46f0e18185c0b,0xc11bc82b876f1515,0x5c7af5c2b0b5665b,0xbc885119110b0b2b,0xb3361fbc2b10b12b,0xf08f56f1881881e2,0x511a1f61535fb31d,0xe15115810b15c15b,0x52e181185c5c1883,0x36f5c5590e5a70df,0xb8950b50bbcf55c5,0x50b15510e556f152,0x60dfdc1e51561f15,0x670df16515b15411,0xc110b1cbcb2afdc1,0x2e15158112b146f5,0x519151559551e155,0x61f1550b15510e51,0x1f7f3af1e5b70df5,0x5c15160e510e508f,0xf1e155112b1810b1,0xf15ccb5c5c172f72,0x50b50b50e151516a,0x1562e5360df6565b,0xdf0b5b0b50b10b5,0x1150e0b15f0b0b77,0xb0b110b0b10b0b15,0xb1b31df76f151150,0xe10b4d115150b110,0xb1bc154d14dbc51,0x5bc51e10b0b18181,0x5c20dfbc5bc4d50b,0xbe21df5c0b15bc2e,0x10b5c151155c61f0,0xdb1515135f815115,0x7b87b8b7beb0300e,0x97b7b27b01e7b303,0xb0dbdb7bebeb9eb,11]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[ym,y1,y4,y0,y3,y2a,y5],[y8,yc,y1,y4,y6,y3,y2,y5],[yx,yc,y1,y4,y0,y3,y2,y5],[yc,yA,y0,y6,y3,y2,y5],[yc,y1,y6,y3,ye,y2,y5],[y8,yc,y1,y6,y3,y2,y5],[yc,y1,y6,y3,y2,yb,y5],[yj,yc,y1,y6,y3,y2,y5],[yx,yc,y1,y0,y6,y3,y2,y5],[yc,y1,y0,yI,y6,y3,y2],[yN,yc,y1,y0,y6,y3,y2],[yc,y1,y0,y6,y3,y2,y9,y5],[yc,y1,y0,y6,y3,y2,yh],[yD,yc,y1,y0,y6,y3,y2],[yc,yf,y1,y0,y3,y2,y9,y5],[yy,yc,yf,y1,y0,y3,y2,y5],[y1,y4,y0,y4H,y3,y2,y5],[yc,y1,y4,y0,y3,yo,y9,y5],[y0l,yc,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y0H,y2,y5],[yc,yB,y1,y4,y0,y3,y9,y5],[yj,yc,y1,y4,y3,ye,y2,y5],[y00,yc,y1,y4,y0,y3,y2,y5],[yc,y1,yw,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y2,yK,y5],[y8,yc,y1,y4,y3,y2,yb,y5],[yc,y1,y0,yP,y3,y2,y5],[yc,y1,y4,y0,y3,yM,y2,y5],[yc,y1,y4,yr,y0,y3,y2,yh],[yc,y1,y4,y0,y3,yb,y9,y5],[yy,yc,y1,y4,y0,y3,yb,y5],[yq,yc,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y2,yb,yh],[yc,y1,yC,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y0b,y2,y5],[yj,yc,y1,y4,y0,y3,y2,yh],[yj,yD,yc,y1,y4,y0,y3,y2],[yc,y1,y4,y0,y3,y01,y2,y5],[yc,ym,y1,y4,y0,y3,y9,y5],[yc,ym,y1,y4,y0,y3,y2,yh],[y1,y4,y0,y0k,y3,y2,y9,y5],[y1,y4,y0,y0k,y3,y2,y5],[yc,yO,y4,y0,y3,y2,y9,y5],[yc,yO,y4,y0,y3,y2,y5],[y1,y4,y0,y0t,y3,y2],[yc,yk,y4,y0,y3,y2],[y2C,y1,y4,y0,y3,y2],[y1,y0B,y0,y3,y2,yl],[y1,y0B,y0,y3,ye,y2,y5],[y8,y1,y0B,y0,y3,y2,y5],[y1,y0B,y0,y3,y2,yh],[y1,y4,y0,y6,y3,y05,y2,y5],[y1,y0,y6,y3,y05,y2,y5],[yf,y1,y0,y3,y05,y2,y5],[y1,y4,y0,y3,y05,y2,yo,y5],[y1,y4,y0,y3,y05,y2,yb,y5],[yy,y1,y4,y0,y05,y2,y5],[y1,y4,y0,y05,y2,yh],[yn,y1,y4,y0,y3,y2,y1x],[y1,y0,y6,y3,y2,y1x,y5],[y1,y4,yr,y0,y3,y1x,y5],[yi,y0,y6,y3,y7,y2,y5],[y8,yi,y4,y0,y7,y2,y5],[yi,y4,y0,y3,y7,y2,yb,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1459 [0x87b7b447b80e7b55,0x901609aa07b41131,0x2db1e0ab8a1910b0,0x307b822880afa7f8,0xaf800ccf7bdbdb30,0x18f1e7b4b4b7b7b8,0xe900e9891ba337b,0x9898660df30031e8,0xb0b0b9af89989880,0x8f98c70df2b004b4,0x92b98ca330b0b2b2,0x2b2b92b8af0e2b0e,0x87b7bab89948f38f,0xe7b8227b0227b828,0xb7b01e7b88f80080,0xb7b58faaf87b03f7,0x7b2b002b2b0b0b87,0xbcc0b2b7b82b68f,0x2b222b2b7b7b337b,0x7b78f2e7b2b0e7b,0x9b7fcc7b09db8c4b,0xf7bdb0e0dbdb828c,0x7bdb0020dbdbd70d,0xdb921df811dfdbdb,0xdb2db7bdb22fadb,0xf8000e7b0edb31f0,0x20b0e7bbaf1e7b38,0x51f7b21b51f0b27b,0xb51fcc7bdb7b0b0b,0x51f4b1b220b4b4ba,0xdf4b51f51f1aff4f,0x4b4b51f27b7b2f70,0x8f80b0b7b7bb20df,0xfecebdb905f7b7b4,0x2b803fdafdb2ebca,0x96d91b220b4b6d33,0xda26deb21e9b11df,0x6d3eafa6d0b1b0b6,0xc0e6d18f6d3a00df,0xf58f990b0be41dfc,0x7b9ccf41df0b0b78,0x240f0051df40f4b0,0x3390e7b4b4b0e40f,0xe9c7f940f97b21e0,0xb40f3003240f7b21,0x8cb8acb7b7b99007,0x828b205dacb151df,0xb04f050588acbacb,0x91190303102087b7,0xdf00b181007b5001,0x251df4acba27b080,0x1a1a10b0513d59a4,0x351df1a1a13d515a,0x4f13100b931938a1,0x4b7b22a339af8d1a,0x7b11e9f11df9894b,0x4b32a7b18c18a17b,0x991e7b097b12f34b,0xb28f9b1156514bb1,0x7b227b3b3b331bb7,0xb1180df3815af183,0x3227b130f18217b7,0xf1e7b097b2b33b3b,0x5213919317b451d,0x651df131d9f551df,0x51df0b451df751df,0xf74851df4bbe9f95,0x657b24bbe7f24903,0x3f55faaf9b1bb151,0x5a51df4650574bbf,0xb3355f958fb51df6,0x87aff9f83887b227,0xb6b7b8227b7b2438,0x7ba0f3a0f83227b7,0x19317bc51df2b809,0x1df3b00b68f8d139,0x6b3421dfed0b0bc5,0xf0678fe51dfd51df,0x5417b326f2407be1,0x521f51df14121651,0xf56061df11441056,0x505280df519161d,0x2020151dfcaf1edc,0xdf0103351df251df,0xdf199dcf51df851,0x80df011059919128,0x380df380df280df2,0x70df1dc2e0dc51e1,0xdaf30e060644616,0x500b565650b5a506,0xbeafa0b6562e509c,0xb9c59c0b9c0baa0,0xa59c0ba9ca0ba0b5,0x51dfa51df651df5a,0x50a9ca9ca5061dfd,0x6c5b5ba5a5a9ca9c,0xff0f5b50c1e055b0,0x55b5f0f0cec5770d,0xc0c480df0cc2e05b,0x361df0261df00c09,0xc0ccccc0e41dfcc0,0xff0f0ccc0cc00c09,0xdfb51df751df0cf0,0xf0cf0f0c161dfe51,0x5660e066051e05f0,0x5051e02e65660b66,0x51df7b0050505050,0xb07b050607b82f00,0x65657b487b56657,0x27721e6ee01b03fe,0x631e062e026621e0,0x6ed302039660db03,0xdb00303602388e3,0x60239b2e30033929,0x3e369b3966366303,0x60602060306031e0,0x302030b0920e0600,0x2372e32002002020,0x62620e023636363,0x3c2f109193133020,0xe3004b4b0909004b,0x9a8f93461df39390,0xc2f3680df3004b1d,0x30b023eb0e3661df,0x3cb3003e3de0300,0xb011e023cb300c2f,0x61df101313c2f13c,0x31001913861df137,0xcb680df62e100110,0x31e02e1761df1cb,0xe010060601010306,0x103c2f0661dfc2f0,0x3113601010c2f030,0xa2e1611313861df1,0x7cae06001e10e01,0xc60c662523b43b2e,0xb0db0031f00f0060,0x7c2320e3007ceb0d,0xb97ceb7c7c27c20e,0xb04b4b007cebeb9e,0x3221e33b3b0e00b0,0x1df0303313363b2e,0x990099009460df96,0xb0a61df303003300,0x390e30e0330bf034,0x392e3c61df31f64e,0xfd3fbb0e62e31c63,988344997405]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[yi,y4,y0,y7,y2,y9,y5],[yv,yi,y4,y0,y6,y3,y2,y5],[yv,yi,y0,y6,y3,y2,y5],[yv,yf,yi,y0,y3,y2,y5],[yv,yi,y4,y0,y3,y2,yo,y5],[yv,yB,yi,y4,y0,y3,y2,y5],[yv,yi,y4,y0,y3,y2,yb,y5],[yv,ym,yi,y4,y0,y3,y2,y5],[yi,y1,y0,y6,y3,y2,yl],[yi,y1,y4,y0,y3,y2,yb,yl],[yi,yn,y1,y0,y6,y3,y2],[yi,yn,y1,y4,y0,y3,y2,yb],[yx,yi,y1,y4,y0,y3,y2,y5],[y1,y11,y0,y6,y3,y2,y5],[yi,y1,y0,y6,y3,y2,yb,y5],[yx,yi,y1,y0,y6,y3,y2,y5],[yi,y1,y0,yI,y6,y3,y2],[yN,yi,y1,y0,y6,y3,y2],[yi,y1,y0,y6,y3,y2,y9,y5],[yi,y1,y0,y6,y3,y2,yh],[yD,yi,y1,y0,y6,y3,y2],[yf,yi,y1,y0,y3,y2,yb,y5],[yf,ym,yi,y1,y0,y3,y2,y5],[yf,yi,y1,y0,y3,y2,y9,y5],[yy,yf,yi,y1,y0,y3,y2,y5],[y1,y1Y,y4,y0,y3,y2,y5],[yj,yi,y1,y4,y0,y3,yo,y5],[yS,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,yo,y9,y5],[y0l,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y29,y3,y2,y5],[yi,y1,y4,y0,y3,y0H,y2,y5],[yj,yB,yi,y1,y4,y0,y3,y5],[yB,yi,y1,y4,y0,y3,y9,y5],[yi,y1,y4,y0,y3,y2,y06,y5],[yi,y1,yw,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,yK,y5],[yi,y1,y0,yP,y3,y2,y5],[y1,y0F,y4,y0,y3,y2,yb,y5],[yi,y1,y4,y0,y3,yb,y9,y5],[yy,yi,y1,y4,y0,y3,yb,y5],[yq,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,yb,yh],[yD,yi,y1,y4,y0,y3,y2,yb],[yi,y1,yC,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y01,y2,y5],[ym,yi,y1,y4,y0,y3,y9,y5],[y1,y0G,y4,y0,y3,y2,y9,y5],[y1,y0G,y4,y0,y3,y2,y5],[yG,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y1h,y3,y2,y5],[y1,y0,y6,y3,y7,y2,yl],[y8,y1,y4,y0,y7,y2,yl],[y1,y4,yz,y0,y3,y2,yl],[yt,y1,y4,y0,y3,y2,yl],[y1,y4,y0,y7,y2,y9,yl],[yR,y1,y4,y0,y7,y2],[y1,y4,y0,yJ,y7,y2],[yn,y1,y0,y6,y3,y7,y2],[y8,yn,y1,y4,y0,y7,y2],[yn,y1,y4,yz,y0,y3,y2],[yt,yn,y1,y4,y0,y3,y2],[yn,y1,y4,y0,y3,y7,y2,yb],[yj,yn,y1,y4,y0,y3,y7,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1019 [0xdff61df3e69dc0e6,0x61df660efc0bf071,0xb600fd333e6333bd,0x1df0e34b4b000e34,0xf334b1d0099ad17,0x303c0e010f003301,0x71df365b033030e0,0x6c0db0e09dd1f602,0x4e020eb04b04b06c,0x1df4e07c4b07c02b,0x5bd1f45f74b0037,0xc04b0c2c7c0db5e,0x81e04b7c2e0207c0,0x190ab780df2004b0,0xdb0dbbc91a26039,0x10df06c31f31f86c,0x7c6c171df961df09,0x9a8f471df93e036c,0xc30e00b0b027c7c2,0x4b2c02e7c3571df7,0xdfab7c6c06c4b6c,0x1df4b09a8f90ab86,0xe0a61df9461df57,0xc0a01d02c7c2e0db,0x671df0031f0e0207,0xc7c01d4b0e01d0e0,0xab2e4b1e020b20b7,0x24b7c21e4b6c6c4b,0xf004b4bb20df0e4b,0x771df0eb02eba60d,0xc0e34b3871df30bf,0x39933661df3396c6,0xa00df33a30b323eb,0x4b6e04b1d1e00e3,0xc090392c7c030e03,0xdffaf003030e0207,0x78bd6f389fabef0,0xb028b0fc971df0cb,0x25003b9e028bacba,0x7c07c5e0911932,0xb71dfa71df7c003b,0x1df26b200880df7c,0xe0a00dfabc71dfa7,0xdf2a2c71df7c8b20,0x6005b013d00fcb71,0x7cabbb2271dfa1a2,0x228b0fc3d010a200,0x347fbb8fca218b6b,0x1933ad7c30e9334b,0x34b33a113137c191,0x9b334b1d004b4b0e,0x33b3c61df19bb0bb,0xb13113ad7c33221e,0x3b0e33b332113133,0xbb7301333b7c003b,0x1dfbb233d61df37f,0x1bb9b91bb0abbb76,0xfbb7d71dfe61dfbb,0x2d71df3d4fbb861d,0x8b7c33223383abbb,0xf33236b3237c4e3,0x1cb233007c2b0e3a,0xf3b8b206f3b40194,0xdf605053b091f61d,0x2201e6071df66160,0x1100990911938150,0x663b6971df771df0,0xabbb2871df8b8b4f,0x2b4b5e04b003c03c,0xf71df4be71df002b,0xdb0181df200081df,0x22bf04b004b1bf0,0x1511520e01b1e0eb,0x662b1e10b5110e51,0xe01152b15bc2b161,0x542e50e02b1e0757,0x2e0505582f052e01,95734823995657733,0xe71df2e052c052e,0x5b15166dc5052b55,0x2b141fcfc1bf1215,0x1550e155b1515151,0x62e061611e062e01,0xe02bfae04d2e01e1,0xe0a2e05b6e01441c,0xdf2e0a11aee0b8fa,0x1e0a014bf3bf1581,0xb8f4b026e0201e1,0x203c02001b000c0,0x2b2b4b000e0c00c0,0xe20ec2000e2800,0xe5bc2b52b656602,0x2b1e12b21f5b52b6,0xc005865bc2baa6,0x51e00c1e051e0cc5,0x50c550c0e02b1e02,0xc5e06c050c55254,0x450c555b550c4e05,0xe0500581df50e025,0x243bf5855080c0c0,0x1df050521f5c8f05,0xb4bf50052b502098,16934]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[yn,y1,y4,y0,y7,y2,y9],[y0g,yn,y1,y4,y0,y3,y2],[y8,y1,y4,y0,y6,y7,y2,y5],[y1,y4,yz,y0,y6,y3,y2,y5],[yx,y1,y4,y0,y7,y2,y5],[y1,y4,y0,y0e,y3,y2,y5],[yZ,y0,y6,y3,y7,y2,y5],[yA,y0,y6,y3,y7,y2,y5],[y8,y1,y0,y6,y7,y2,y5],[y1,yz,y0,y6,y3,y7,y2,y5],[y1,yz,y0,y6,y3,y2,y5],[yt,y1,y0,y6,y3,y7,y2,y5],[yt,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y7,y2,yb,y5],[yj,y1,y0,y6,y3,y7,y2,y5],[yx,y1,y0,y6,y7,y2,y5],[y1,y0,y0e,y6,y3,y7,y2,y5],[y1,y0,y0e,y6,y3,y2,y5],[y4I,y1,y0,y6,y3,y2,y5],[y1,y0,yI,y6,y3,y7,y2],[yN,y1,y0,y6,y3,y7,y2],[y1,y0,y6,y7,y2,y9,y5],[y1,y0,y6,y3,y2,y36,y5],[y0g,y1,y0,y6,y3,y7,y2,y5],[y0g,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y7,y2,yu],[yH,y1,y0,y6,y3,y7,y2],[y8,yf,y1,y0,y7,y2,y5],[yf,y1,yz,y0,y3,y2,y5],[yf,yt,y1,y0,y3,y2,y5],[yf,y1,yr,y0,y3,y7,y2,y5],[yf,ym,y1,y0,y3,y7,y2,y5],[yf,y1,y0,y7,y2,y9,y5],[y1,y4,y4J,y0,y3,y2,y5],[y8,y1,y4,y0,y7,y2,yo,y5],[y1,y4,yz,y0,y3,y2,yo,y5],[y1,y4,y37,y0,y3,y7,y2,y5],[yS,y1,y4,y0,y3,y7,y2,y5],[y1,y4,y0,y7,yo,y9,y5],[y1,y4,y0,y3,y1I,y2,y5],[y1,y4,y0,y0H,y7,y2,y5],[yB,y1,y4,yz,y0,y3,y2,y5],[yB,y1,y4,y0,y7,y9,y5],[y8,yX,y4,y0,y7,y2,y5],[y8,yV,y4,y0,y7,y2,y5],[y8,y1,yw,y0,y7,y2,y5],[y8,y1,y16,y0,y7,y2,y5],[y1,y4,y0,y7,y2,yK,y5],[y1y,y1,y4,y0,y7,y2,y5],[y8,y1,y4,yz,y7,y2,y5],[y8,yt,y1,y4,y0,y7,y2,y5],[y8,yt,y1,y4,y0,y2,y5],[y8,yt,y1,y4,y7,y2,y5],[y8,y1,y4,y0,y7,y2,yb,y5],[y8,y1,y4,y0,y7,y2,yu],[yH,y8,y1,y4,y0,y7,y2],[y1,y0,y17,y3,y7,y2,y5],[y1,y4,yz,y0,y7,y2,y9,y5],[y1,y4,yz,y0,y3,y2,yu],[yH,y1,y4,yz,y0,y3,y2],[y1,y4,yz,y0,y17,y3,y2,y5],[y1,yz,y0,y17,y3,y2,y5],[y2G,y1,yz,y0,y3,y2,y5],[y1,y4,yz,y0,y3,y2,y4K,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1485 [0x55bdc5aa6dc221e1,0x252b2b2c8f22fc26,0x98f050c552522525,0xc3b53b52e00c3e0,0x542022e051e00c55,0x1bcbc62b13f0ba5,0x9151156000b00302,0xbc02f1e10b511591,0xe181e1211bc22199,0x250e02009090e01,0x50152595594e050e,0xb9db0e03051e00b0,0x82b2b0023c3d3d9d,0x2a80df22dbdb3e28,0x900920302a81df0e,0xb81df4b1e099009,0x2204b20220200228,0x9db2b2bec0e0204b,0x3c3c2b8ec0d0d2b9,0x32b33f32b2bc81df,0xcbc2b2b99b81df2b,0x6bf5bfd81df882bb,0x9ec90093191df7bf,0x91df291df002b04b,0x392e02b2b000e933,0x331b0b3023eb393,0x91df34b38bf33002,0x4b393c3933691df5,0x2e989bf00d81df00,0xe93c9891b21e033,0x2080b1b0b8028eb2,0x99008e71df883003,0x990e894b4babf898,0xdf9bbf88bf03c92f,0xdf2eb080b91dfa91,0x4bc91df0032b9c80,0x3dec26beb2abf330,0xf4e2ec0e92bdb3d,0x1df9922a61df96fc,0x6e2d91df882bc2f7,0x4b2ec90922e91df,0xdb2f91df0e0d91df,0x1b32081df009db9,0xa1df01e29ec293e,0x2a80df22020b1b0b,0xe02a80df021a1df0,9042705783128496,0x4b20222e01b0e02,0xf1d3e0a0020e086f,0xe01d20800591df5b,0xdf00e202002a1df1,0xe20db0e202001a1,0xb2020b4b22e020,0x3e4b224bb3f21b,0x284b4b691df6bf4b,0x20bf34f3e24b4b3e,0xa1dfec3ccbfdb992,0x2b2b2bbf2fc21bf4,0xbf2ec1e25a1df5e2,0x200280033e0992d,0xb2ec92e0204b04b2,0x99db2eb005a1df04,0xe09ec291e23883db,0xeb002020b1b0beb0,0xe2eb2eb1e2eb2002,0xe04b00a81df023f0,0x291df7bf4b00d0f3,0x91dfe91df4b9bf00,0x9a1df08a1df200f,0x22bf04b4bdbf06d0,0x20e0cd0020e0eb0,0x20a2f001b00b8f4b,0x1df4b000e0c00c00,0x2000e2800391df19,0xc2dbccb0200e20ec,0xccbbcbcaabccbbcb,0xcbc2b0ebccb8b0bb,0xf300ebc81ebc1e3b,0x30238b2e39e03000,0x6e095e00e31e00b0,0x8b23880b0b830e03,0xe82e031e00b08028,0xcbc80df0470dfcb0,0x230f8b2ba1df003a,0xdfca1df002acbad0,0xefc22fcfc2b0fda1,0xfcadcbfcaafc44f1,0x2fccb2bda1df8b1e,0xafcfc2fc7cbfc2fc,0x9090e024e059090a,0x51e00b0501525955,0x1bc1ea1df40b052b,0x16000bfa1df52502,0x5005910502450050,0xffc2240b1df8b220,0x1fc22fcfc4aafc42,0xb1df0b1df1e2fc1e,0x22962fc0e252541,0x502009090e050050,0x85ea1df52e0250e0,0x3e00e52559594253,0x1515fcc3f1e00b05,0x5112b1121fc2211a,0x102518b51e191512,0xafc85f115518b210,0x63e12b1dffc221e1,0x1bc2b91931e160e1,0x113391155991162e,0xc112f2e155cb2b2b,0x93311f11df1e199b,0xe180e1cbbc2b2b19,0x3110b1e1a1bc1bc3,0xb0e1bcbc2bbc110e,0x51bbc61df75f0e12,0x91418bc81df21f15,0x2b0e15b51151e155,0x2b110e31e15b5115,0x190e153e1414cb2b,0x81df65bc13656ce5,0xb80e684b1df15bcd,0x6638811391c68992,0x4e50e151510e82b3,0x62b43f60f481e599,0xe10b5110e5115115,0xc7bf70f16166b2f1,0xe154b1df1511bc1b,0xe51151153e141f66,0xdf1a652f114d5110,0x5005055815bc191,0x52550052b5093e,0x1df1e05050552055,0x14fc2569dc20e05b,0xe05b1df57e052155,0x51542e52e0291df1,0xdf51e00e56b1df0,0xe0251e00c2e050b3,0x50c550c0e0391df1,0x50290df050055154,0xd8f2e52e0550e050,0x320557b1df4b5025,0x8b2e58e032501e50,0xe51e00b0508b1df5,0xd8f41558bd8f00]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[y2H,y1,y4,yz,y0,y3,y2,y5],[y1,y4,yz,y0,y3,y2,y2F],[y4L,y1,y4,yz,y0,y3,y2],[y1,y4,yz,y0,y3,y2,yb,y5],[ym,y1,y4,yz,y0,y3,y2,y5],[yt,y1,y4,y0,y7,y2,y9,y5],[yt,y1,y4,y0,y3,y2,yu],[yH,yt,y1,y4,y0,y3,y2],[yt,y1,y4,y0,y3,y2,y2A,y5],[yt,y1,y4,y0,y4M,y3,y2,y5],[yt,y1,y4,y0,y3,y2,y2I],[yt,y1,y4,y0,y2J,y3,y2],[yt,y1,y4,yr,y0,y3,y2,y5],[yj,yt,y1,y4,y0,y3,y2,y5],[y1,y0,yP,y3,y7,y2,y5],[y1,y4,y0,y7,yM,y2,y5],[y2E,y1,y4,y0,y3,y2,y5],[y1,y4,yr,y0,y3,y7,yb,y5],[y0g,y1,y4,yr,y0,y3,y5],[y1,y4,y0,y7,yb,y9,y5],[yq,y1,y4,y0,y7,y2,y5],[y1,y4,y0,y3,y1o,y2,y5],[yH,y1,y4,y0,y3,y7,y2,yb],[y1,yC,y0,y3,y7,y2,y5],[y1,y4,y0,y3,y2D,y2,y5],[yj,ym,y1,y4,y0,y3,y7,y5],[yj,y1,y4,y0,y3,y0u,y7,y5],[yj,yH,y1,y4,y0,y3,y7,y2],[y1,y4,y0,y01,y7,y2,y5],[y1,y4,y1Z,y0,y3,y2,y5],[ym,y1,y4,y0,y7,y9,y5],[y0m,y4,y0,y7,y2,y9,y5],[yO,y4,y0,y7,y2,y9,y5],[y1,y4,yp,y0,y7,y2,y9,y5],[y1,y4,yp,y0,y7,y2,y5],[yG,y1,y4,y0,y7,y2,y9,y5],[y1,y4,y0,y0u,y7,y9,y5],[y0g,y1,y4,y0,y7,y9,y5],[y1,y4,y0,y7,y2,y9,yu],[yH,y1,y4,y0,y7,y2,y9],[y1,y0,y3,y7,y0r,y2,y5],[y1,y4,y0,y3,y7,y0M,y2,y5],[y2K,y1,y4,y0,y3,y7,y2,y5],[y1,y4,y0,y3,y0u,y2,yu],[y4N,y1,y4,y0,y3,y2,y5],[y0g,yH,y1,y4,y0,y3,y2],[y1,y4,y0,y4O,y3,y2,y5],[y1,y4,y4P,y0,y3,y2,y5],[y1,y0,y2b,y6,y3,y2,y5],[yf,y1,y0,y2b,y3,y2,y5],[y1,y4,y0n,y0,y6,y3,y2,y5],[y1,y0n,y0,y6,y3,y2,y5],[yf,y1,y0n,y0,y3,y2,y5],[y1,y4,y0n,y0,y3,y2,yo,y5],[yB,y1,y4,y0n,y0,y3,y2,y5],[y1,y4,y0n,y0,y3,y2,yb,y5],[ym,y1,y4,y0n,y0,y3,y2,y5],[y1,y0,y6,y3,y2,y38,y5],[y1,y4,y4Q,y0,y3,y2,y5],[y4R,y1,y4,y0,y3,y2,y5],[y1,y0,y4S,y6,y3,y2,y5],[yv,yA,y0,y6,y3,y2,y5],[yv,y1,y0,y6,y3,y2,yb,y5],[yv,y1,y0,yI,y6,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1482 [0xe050521558b1df24,0xb507b1df5290df3,0xe50e01542e500335,0x1e0256e050b50e01,0xb25525d8f2e50e03,0x6218b2a1f2418bfb,0xf556219b1df155dc,0xb0e54e052e0ab1d,0xe05b30df051541e5,0xb1df550e09bff0f4,0xb1df50055ab1df54,0x50c3e0581df50e06,0x5450c554d550c4e0,0x45855080c0c0e051,0x55143bd8f41559cf,0x50e0580550605521,0x50e01541e50b0e,0x2e00e58556688006,0xe561f0e50b054e05,0x5855082e0525d8f1,0x81082181197f305,0xb33abf26b822b306,0x11312b0921130e13,0x20e130fbe1221128,0x2cb221155b1510e3,0x52151eb1df12b131,0x10599590e1dcf4e1,0x5010059559190505,0xa1df2553500550b1,0xffb1dfeb1df5515b,78828464257895453,0x62f3e1418b211210,0xfc8f2e4bbbbd61df,0x5450e42b11228bbb,0x15946641c1df4244,0xf63f115b51159151,0xa91df21f11bbe61d,0x5951141e1811bbcb,0x5025208bb91df559,0x595940c1df502050,0x550b15005401e545,0x151c1df0543bf400,0xe3a0f3a0f330505,0xf83832b43e20924,0xe26b243e2422a0fa,0xc91df559592e5351,0x55993052b550208b,0x15005400e545595b,0xebf21fb1df00550b,0xdf2443c1df100124,0x4bf45005150204c1,0x13b15153b64f426b,0x91512518119cb221,0xdf250105595951e1,72155818066250913,0x11e5ebf100550b15,0x3b3be3f115541121,0xc2e12bda1df221e1,0xcbfdc116145c1dfd,0x112b14cb11fc14cb,0x1550e1510e56c1df,0xdf5b16197c1df61e,0x18c1df141fcfc4a1,0x6fc28c1df2b6dc6e,0xe2b2e355b352b141,0xb55112b1df1b1df3,0xc1df2b442b2b9662,0xcc1dfbc1dfac1df9,0xdf46c1df2b91dc6,0xf52fc25510e56549,0xc1df5ec1df55dc1d,0x5fbf1510e510e519,0xe560e5190e51515,0x1ac1dffc5a1df551,0x155b15166a5f5515,0xe1fc21fcdbf70f16,0x151bc1df14ab1df1,0x1550e155b1515fbf,0xd151a674f3e1462e,0xdf11c1df12fc2154,0xe51521515151cc1,0x1df25005153e0500,0xc1df15053c1df10d,0xf1e0505050500e5d,0x9550205520e01d1d,0x22d1df0505ec1df1,0x3d1df1e500519020,0x1df50e027e050052,0x1df2d1df5153e01d,0xbf11e55b0e54153d,0x4d1df050e00e5f,0x85e0154191196e09,0x4d1df050648110,0xc550c15152e00c,0x500e541021e052e,0x91811552010883b1,0xe101101001011911,0x101021203b105051,76578792580666675,0x9094b93db3db1e1,0xb4b4b88ec90e4b83,0x4b294b090ec21b82,0x80e4b1d00b0b02eb,0x38310f0e80204b0e,0x10f1e810f3030a8a,0xf00b0b028b823003,0x961dfde2f3020810,0xe34b4b34bdb3090,0x23eb39039ad5d1df,0x90df0e3e2f3030b0,0xe2f3c3e2f334b1d5,0xf10f30a03e2fe2f3,0x33000e310f10f310,0x23021e3030b0238b,0x161d7d1df36d1df3,0x8b29d31bb202318b,0x909dbdbec4b590df,0xc834b3ac10f4b4b0,0x4b9090e4b1d24b2a,0x90500b0b0ecec0e,0x3133101021206131,0x91e1011015119119,0x5119119610120500,0x9093e1886101101,0x31b34b4bec4bdbdb,0x904b9ecece2fe2f0,0xb4b0b204b24beb2,0xe4b1dacac4b4b01b,0xdb334b4b22002283,0x1dacac004b4b99db,0xf2eb4bec4bec0e4b,0x1ddb1d0edb4bdb88,0x20dbdb8d1df1ddb0,0x2db1ddb001ddb2db,0xa00db1d0edb1ddb,0x1d9d1df1d1d4b4b0,11316253]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[yN,yv,y1,y0,y6,y3,y2],[yv,yf,ym,y1,y0,y3,y2,y5],[yv,yS,y1,y4,y0,y3,y2,y5],[yv,y0l,y1,y4,y0,y2,y5],[yv,y1,y0,yP,y3,y2,y5],[yv,y1,yC,y0,y3,y2,y5],[yv,y1,y4,y0,y0b,y2,y5],[y1p,y1,y0,y3,y2,y5],[y1,y18,y0,y3,ye,y2,y5],[y8,y1,y18,y0,y3,y2,y5],[y1,y18,y0,y3,y2,yh],[yf,y1,y0,y1z,y3,y2,y5],[y4T,y1,y0,y1z,y3,y2,y5],[y1,y4,y0,y3,y39,y2,y5],[y4U,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y1z,y3,y2,yh],[y1A,y4V,y1,y0,y3,y2,y5],[y1,y4,y0,y3,y4W,y2,y5],[yf,y1A,y1,y0,y3,y2,y5],[y1A,y1,y4,y0,y3,y2,yh],[yf,y1,y0,y3,yT,y2,y5],[y1,y4,y0,yT,ye,y2,y5],[y8,y1,y4,y0,yT,y2,y5],[y1,y4,y3a,y0,y3,y2,y5],[y21,y1,y4,y0,y3,y2,y5],[y1,y4,y0,yT,y2,yh],[y1,y4,y0,y3,yT,y2,y3b],[yf,y1,y0,yT,y2,y5],[y1,y4,y3a,y0,yT,y2,y5],[y1,y4,y0,yT,y39,y2,y5],[y4X,y1,y4,y0,yT,y2,y5],[y21,y1,y4,y0,yT,y2,y5],[y1,y4,y0,yT,y2,y3b],[y1,y22,y0,y3,y2,y5],[yf,y0z,y1,y0,y3,ye,y2,y5],[y4Y,y1,y4,y0,y3,y2,y5],[y00,y0z,y1,y4,y0,y3,y5],[y1,y4Z,y4,y0,y3,y2,y5],[y0z,yX,y4,y0,y3,y2,y5],[y50,y1,y4,y0,y3,y2],[y1,y0,y6,y3,y2,yE,yl],[y1,y4,y02,y0,y3,y2,yl],[yQ,y1,y4,y0,y3,y2,yl],[yn,y1,y4,y02,y0,y3,y2],[yQ,yn,y1,y4,y0,y3,y2],[y1,y0,y6,y3,ye,y2,yE,y5],[y8,y1,y0,y6,y3,y2,yE,y5],[y1,y02,y0,y6,y3,y2,yE,y5],[y1,y02,y0,y6,y3,y2,y5],[yQ,y1,y0,y6,y3,y2,yE,y5],[yQ,y1,y0,y6,y3,y2,y5],[y0R,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y2,yE,yh],[yf,y1,y02,y0,y3,y2,y5],[yf,yQ,y1,y0,y3,y2,y5],[y8,y1,y4,y0,ye,y2,yE,y5],[y0R,y1,y4,y0,ye,y2,y5],[y1,y4,y0,y3,y51,y2,y5],[y52,y1,y4,y0,y3,y2,y5],[y8,y1,yw,y0,y3,y2,yE,y5],[y8,y1,y4,y0,y3,y19,y2,y5],[y1,y4,y0,y3,y19,y2,y5],[y8,yQ,y1,y4,y0,y3,y2,y5],[y1,y02,y0,y3c,y3,y2,yE,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1826 [0xe4b21b4b0b24b20b,0xb51f4b51f1e4bdb0,0x1f4b224b4b2251f4,0xf2e4b51f4b51f25,0xd02b0f2cb10f2ac1,0xac0050248b265655,0xd1df0e121a101010,0xdfd60df0e1002e17,0x318131cbacac1271,0x320e130f6e1ac121,0xe1ac09ac113b113,0xa0f3883ac22a0f33,0xf0e6ba0f22a0f422,0xf3a0fa0f0e322a0,0x100131314409a0fa,0xb2b2b11001331e10,0xe25d8dd80e1414c,0x90df72acf8ad1df8,0xcf2b885d28827286,0xc1f22772acf5dada,0x8282b8acf72c1fad,0xc1f22acf72288227,0x5051e272acfbd1df,0xe10e51582111e810,0x501101cd1df0e123,0xdd1df9b112211500,0xb9b12b101103e155,0xb53b5251158152b9,0x55b15153b2e53b53,0x152bd1df77275b3b,0x151152113d122151,0xd113d1d30dfd30df,0xe20221e122115153,0xb0805d85d0e80800,0x3bb03cb831e282,0x883e28790df00b0b,0x9c1e282b0805d85d,0xb0b006bbb09ccb8,0xe8105058790df0,0xe1002e15518201,4822528061407504,0xb12b101103e19529,0xb0500e51181cb9b9,0xdf07720790df75b5,0xb19119115520b790,0x3223229c119c03b,0x30b003bb03e35d0,0x2372b5d37890df33,0x33010338d1050533,0x223201105e195931,0x3e35d0037890df3,0x372b5d3030b003bb,0xb03372305005332,0x9c11313bb0911955,0xfc0e2311335b5b55,0x5d0ecb0cb0cbfccb,0xb7cb0cb05dfccbfc,0xcb0e283838bcbcb8,0x72cbcbf2fcbcb227,0x500cb0e0bcb003a0,0x3211fccb8d8d1651,0x1e8f6e151211e515,0x211511990df6152e,0x251e10e5f2ffc112,0x15815cb9b9b196e1,0x505025201e595951,0xe95595525591533,0x94e5300550b15015,0x552559150520550e,0x5500550b15019959,0x565656521e585588,0x2cb5b655b151562e,0xd122151152f2fcb7,0x11ed14415115211e,0x102155b1a51515ed,0x51155115cb77e51e,0x2151511e51155115,0xfc0e21efc0151515,0x272fcf2f72cbfccb,0xc5dfc5dfc5d2fcfc,0xf2ffc227fc2fccbf,0x2fd1dfcbcb2b72fc,0xb227cb22cbcb2277,0x526e51e272cbf2fc,0xe5152b2b5f2f5fc2,0x5f2f15521550cf41,0x8d8d16513e52b225,0xe10e5152b211fccb,0xdf6152e1e8f0e123,0xfc1122115b511990,0xcb9b9b138e155f2f,0x5670df0e51152b15,0x540e515fc5255b0e,0xdf552255f2f1551,0x521e52b55fd1df49,0x55b151562e565656,0x1152f2fcb72cb5b6,0x415115211cb12215,0x211515f2f11f2f14,0x5d05d05d05d1e12,0xad1e0700205d05d,0xd0e1dfdd0e70e270,0x1fc1f1e098f728bd,0x7728b2b1e1df8b0c,0x1f027720c1fc1f02,0x1df022070c1f98fc,0x8b2a1b32833cba1e,0x1991599303105005,0xe38d10110011090e,0xdf81a4f0e1002e10,0xf2e1e8f0e1811cd1,0x12b10505118b8da4,0x199529001122109b,0x2b9b01100110991e,0xdf11310100e12b1,0x40df11e010e01199,0x9c19c509c015010e,0x150a1a1a519c19c1,0x562e565659c5a51e,0xca15115aa9c7a9c1,0x2015151441511519,0x20072e1df002b5e0,0xae0db4b04b004b07,0xe02b1e072b2e0ab,0x60441e0155b15115,0xf5e0155b151157e0,0x6e063e0604402e1d,0xc660c0e0ab1e02ab,0x60cbe0abab255b20,0x7b2e0600255b20c6,0xf80031cf9837b7b0,0xb02cf34e1df00310,0x2e0ab2b0e0903007,0xe030b023ab39339,0xe3abab34b3ab33,0xe1df91b21e030090,0xe00b0b03db7b2986,0x7b2cf8007b2e1df0,0xb7e1df7b7b4b4b7b,0x4b22ac384b390097,0xe00b0b09ec4b900,0xdac4b4b1cf004b4b,0x4b8e1df0e4beb4b1,0x4b31e00e26d26d4b,0x94b1d24b277e1df3,0x8e1df4b4b94b94b,0xf30a0b0ba6d6d0,0xb1e0238b2e39e030,0x38cb35e07b3e0338,0x1008b8b85e0388b2,0xe0100130e19e1df,0x9052e1600cb1cf61,0x1990903020331e60,0x90110155b13319,76584412628652549,0xae1df14b10118861,0x96609e1df8bae1df,0x208b4e1df6611050,0x1919090969e1df20,0xf07b60110155b166,503852]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[yQ,y1,y4,y02,y0,y3,y2,y5],[y1,y02,y0,y3c,y3,y2,y5],[y53,y1,y02,y0,y3,y2,y5],[y1,y4,y0,y3,y54,y2,y5],[y1,y4,y02,y0,y3,y2,yh],[yD,y1,y4,y02,y0,y3,y2],[yQ,y1,y4,y0,y3,y23,y2,y5],[y1,y4,y0,y3,y23,y2,y5],[yQ,y1,y4,y0,y3,y2,yh],[yD,yQ,y1,y4,y0,y3,y2],[y0R,y1,y4,y0,y2,yh],[y1,y0,y0S,y6,y3,y2,y5],[yf,y1,y0,y0S,y3,y2,y5],[y1,y4,y0,y3,y55,y2,y5],[y56,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y0S,y3,y2,yh],[yD,y1,y4,y0,y0S,y3,y2],[y1,y0J,y0,y57,y3,y2,y5],[y58,y1,y0J,y0,y3,y2,y5],[y1,y0J,y0,y6,y3,y2,y5],[yf,y1,y0J,y0,y3,y2,y5],[y1,y4,y0,y3,y2L,y2,y5],[y1,y4,y0J,y0,y3,y2,yh],[yD,y1,y4,y0J,y0,y3,y2],[y1,y0,y6,y3,y2c,y2,y5],[y8,y1,y4,y0,y2c,y2,y5],[y0i,y1,y0,y6,y3,ye,y2,y5],[y0i,y1,y0,y6,y3,y2,yh],[y1,y4,y0,y3,y59,y2,y5],[y0i,y1,y4,y0,y3,y2d,ye,y5],[y5a,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,y2M],[y5b,y1,y4,y0,y3,y2],[y1,y4,y0,y0h,y3,y2,yl],[yf,y1,y0,y0h,y3,y2,y5],[y1,y4,y0h,y3,ye,y2,y5],[y8,y1,y4,y0,y0h,y3,y2,y5],[y8,y1,y4,y0h,y3,y2,y5],[y1,y4,y0,y3,y5c,y2,y5],[y1w,y1,y4,y0,y0h,y3,y2,y5],[y1w,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y0h,y3,y2,yh],[y5d,y0A,y1,y0,y3,y2,y5],[y1,y4,y0,y3,y5e,y2,y5],[y0A,y1,y4,y0,y3,y2,y5f],[y0A,y1,y4,y0,y3,y2,yl],[yf,y0A,y1,y0,y3,y2,y5],[y0A,y1,y4,y3,ye,y2,y5],[y8,y0A,y1,y4,y3,y2,y5],[y0A,y1,y4,y0,y3,y2,yh],[yf,y1,y0,y3,y3d,y2,y5],[yf,y0a,y1,y0,y3,ye,y2,y5],[y8,yf,y0a,y1,y0,y3,y2,y5],[y5g,y1,y4,y0,y3,y2,y5],[y2N,y1,y4,y0,y3,y2,y5],[yA,y1,y0,y6,y3,y2,yl],[y1,y0,y6,y3,ye,y2,yl],[y8,y1,y0,y6,y3,y2,yl],[y1,y0,y6,y3,y2,yb,yl],[yj,y1,y0,y6,y3,y2,yl],[yx,y1,y0,y6,y3,y2,yl],[y1,y0,y04,y6,y3,y2],[y1,y0,y6,y3,y2,y9,yl],[yR,y1,y0,y6,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1892 [0xb2b0e07b03007b00,0x34b023ab2e32e0a,0x323033abab3ab03,0x38b1e0ab38b2e3ae,0x1330103361090503,0x9050110153e19090,0x9000e30b307323e0,0x349c113155b1911,0x31e0232e090036e,0x163ab154d191190e,0xcb6e1df610509619,96230395986649104,0x1190e02205009011,0xf1e09c119c155b19,0x6e0966e0448b7e1d,0x7b07b00154d19119,0xe16161016060017b,73753169985867265,0x8e1dfac0e0100606,0x44160101040ac8b0,0xdb00edb1e161161,0xbeb88eb88dbdb82b,0x2eb0392b890db21,0x200e83cf8800b0b,0xb1e82b020785d0e8,0xb020033cb838b88,0x883b1050588b00b,72075452869607937,0x955b901205005011,0xb2b2b13b101103e1,0xf3b3b0500e51181c,0x193b3b5520208b3c,0x3b4d9c119c160191,0x500e53b3b60600e,0x191194855202088,0x33b3bdb33db3b310,0x33b3233b2e307c0e,0x237c333b7c33b332,0xe3b303b033b8b33,0xe33b030b03b004e3,0xc0e37c2bdb30db01,0x30b0207c393398b7,0xb337c7c37c337c30,0x307038b8b37c3c38,0x30b02004e32b2b5d,0xf10505310e38b330,0xe195931330103311,0x50501103e1ce1df3,0x30b3073203b3b550,0x9931ce1df139550e,0xe3b333b9c1131061,0x2055050533b30600,0x19119550e303023,0xb9ec9dbecdb37c10,0x5e283832beb2cb2e,0xeb092092eb22ecec,0xe511552020b1b0b,0xcb2b2b190e15b511,0xb281b3ec83115815,0x97226d36d3cf322e,0x1b0b6da4b6d96deb,0x26d6d2de1dfa6d0b,0x50522eb775d6d6d,0x99591e3020333b3b,0xf110110100133191,0x9953b902205005a4,0xb3b1101101001911,0x5659c5a543b8b2b3,0x9c09c50a56562e56,0x59c9c5aa9cde1dfa,0x3b5aa51e9ca9ca9c,0xc5a5a59caa9c3b44,0x1e059caa9c09c5a9,0x5660b651e602205,0x25050505051e0260,0x502028b07202050,0xd256524425665202,0xe15e0775e09d1e09,0x62e056b415115001,0x8300224cf8de0220,0xb90df1e023bb23cb,0x90990919621610e0,5857765773804513,0x6161001e160e1221,0x2010886109051199,0x119b901011055e16,0x901209005fe1df6,0x9b6161011052e190,0x110f1df1e16116cb,0xb90df7720e090500,0x1990e61e10020202,0x3bb190f1df1fe1df,0x230230e09c119c5,0xe00b03023bb2e37e,0x1090513030020e35,0x3e19090133010336,0x300110b1100e15,0x113000b03372300b,0x1e1337324e013413,0x1153e07072e03303,0x82f02b2e016b455,0x23060e01e100772e,0x3023bb2e35e0230,0x933030020e35e00b,0x3e131610031139,0x3e1221100190909,0x5116131319319330,0x19000b0337230900,0x9c310b13313bb591,0xe0631e1337321e0a,0x10f22008383be020,0x4b3080381e023a20,0x534cfad0031f1df0,0x5911909900310900,0x616100110b1100e1,0x9009012090051133,0x6161011050e19119,0xb01b0e0111f1df9b,0x20eb04b04b0db0d,0x20e03c001b0e020,0x2f1df00e72e024b,0xdb660df660df4b0e,0xb2b4bcd0e1b80db0,0x1b3f1dfcd1b1b0e4,0x1b2bcd1b4f1df202,0xdb1b001b2ebeb2cd,0xfc90df2b4b4bdb00,0x8c2ebeb21b2bc90d,0xcb9b9bcd0e2b8c00,0xdf8c8c4bcd2b4bcb,0xb88f88fcdcd8c5f1,0x6f1dfeb0db03cebd,0xbeb0e2eb27745f22,0x4b0eeb72021beb7e,0xebeb6b0eeb4beb,0x30f7eb22db00dbeb,0x6b6bebeb4bebeb4b,0xb2b7f1df6beb01b0,0x6b6b27eb26b6b222,0xdb00dbeb6b6b77eb,0xebeb0e20e4b01bcd,0x8c08f1df8cd90df2,0xcb22cdf71df8c1b0,0xb4b224bcd3f1dfcb,0xa9fdbcdcd2277ebe,0xb22db77db371dfdb,0x1dfdb2f1df7db72d,0xc4c2db7db25fdb18,0x1df4f1df25f2e1b4,0x25f0e1b277225f5f,0xfbf1dfaf1df9f1df,0x225f7277225f8f1d,0x1bf2772272722727,0xdfeb0db03cebdbcd,0xeb2b7ebcbcb22cf1,0x72eb277ebdf1dfeb,0x4bcdcd0e24b24beb,0x4bcd4beceb00eb4b,0xff1df4bef1df40f2,0xac4b8f1df002df4b,0xb4beb0e1b102df4b,0x40f4b40f4b40f4be,0xc2bf4b40f4b40f4b,0xe1b4b40f4b40f0ee,0xcebebac4bcdcd4b0,0xcebebac4bcdcd4ba,55108752570]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[y8,y1,y4,y0,ye,y2,yl],[y8,y1,yw,y0,y3,y2,yl],[y1,yw,y0,y3,y2,yl],[y1,y0,yP,y3,y2,yl],[y1,y4,y0,y3,yM,y2,yl],[y1,y4,yr,y0,y3,yb,yl],[yR,y1,y4,yr,y0,y3,y2],[y0o,y4,y0,y3,y2,yl],[y1,yC,y0,y3,y2,yl],[y1,y4,y0,y3,y2,y2O],[yj,ym,y1,y4,y0,y3,yl],[y1,y4,y0,y3,y01,y2,yl],[ym,y1,y4,y0,y3,y9,yl],[yR,ym,y1,y4,y0,y3,y2],[yO,y4,y0,y3,y2,yl],[y1,y4,yp,y0,y3,y2,yl],[yG,y1,y4,y0,y3,y2,yl],[y2P,yR,y1,y4,y0,y3,y2],[y2Q,yR,y1,y4,y0,y3,y2],[y1,y0,y6,y3,yJ,y2],[y1,y4,y0,yJ,ye,y2],[y1,y4,y0,y3,yJ,y2R,y2],[y2S,y1,y4,y0,y3,yJ,y2],[y1,y4,y0,y3,yJ,y2,yb],[yj,y1,y4,y0,y3,yJ,y2],[y1,y4,y0,y3,yJ,y2,y5h],[yn,y1,y0,y6,y3,ye,y2],[y8,yn,y1,y0,y6,y3,y2],[y8,yn,y1,y4,y0,ye,y2],[yj,yn,y1,y4,y0,y3,ye,y2],[yn,y1,y4,y0,y3,y2,y06],[y00,yn,y1,y4,y0,y3,y2],[y8,yn,yX,y4,y0,y3,y2],[yn,yX,y4,y0,y3,y2],[y8,yn,yV,y4,y0,y3,y2],[y8,yn,y1,yw,y0,y3,y2],[yn,y1,y4,y0,y3,y2,yK],[y1y,yn,y1,y4,y0,y3,y2],[y8,yn,y1,y4,y0,y3,y2,yb],[y0o,yn,y1,y4,y0,y3,y2,yb],[yj,yn,y1,y4,y0,y3,yb],[yn,y1,y4,y0,y3,yb,y9],[yq,yn,y1,y4,y0,y3,y2],[yj,y0Q,y1,y4,y0,y3,y2],[y0Q,y1,y4,y0,y3,y2],[yn,y1,y4,y0,y3,y0b,y2],[yn,y1,y4,yp,y0,y3,y2,y9],[yn,y1,y4,yp,y0,y3,y2],[yG,yn,y1,y4,y0,y3,y2,y9],[yG,yn,y1,y4,y0,y3,y2],[yx,y1,y4,y0,ye,y2,y5],[y1,y0,y6,y3,y1r,y2,y5],[yZ,y1,y0,y6,y3,ye,y2,y5],[yZ,y1,y0,y6,y3,y2,yh],[yA,y1,y0,y1C,y6,y3,y2,y5],[y1,y0,y6,y3,y2U,y2,y5],[y1R,yA,y1,y0,y6,y3,y2],[yA,y1,y0,y6,y3,ye,y2,y5],[y8,yA,y1,y0,y6,y3,y2,y5],[yA,y1,y0,y6,y3,y2,yh],[y0p,y1,y0,y6,y3,y2,y5],[y8,y1,y0,y6,ye,y2,y5],[yx,y1,y0,y6,ye,y2,y5],[y1,y0,yI,y6,y3,ye,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1991 [0x6cb2b186101160e1,0x14b10cb112f14b11,0xe1cbcbcd19bcd8e,0x4b12f4b22cb0e1cd,0xeb4b14b114b4b12f,0x14b20cb1b2cd0e21,0x14b27117cb122121,0x18c118c1ebeb14b1,0xb3b2b1e1cd11cd3e,0xb13b11eb3b2273b2,0xeb0721b270e213b3,0xf112b1ebeb1eb11,0x2711771221211eb3,0x2e1202df1130f3e1,0x42010cb71205053b,0xe1dcf4e145114141,0x2b0e722441001151,0x4411302df471e422,0xf1ac03b105054e12,0x1430fac11b10202d,0xfe00e141151156b1,0x43b1e6ce06f1df06,0x1e062e01e63e03b4,0x2ba0f2ba0f722a0f,0x1e2a0f424a0f4a0f,0xb2e2424206b1b26b,0xe6b26b421e426b26,0x6b26b242e6b24421,0x2bdd2bdd6b7b7b6b,0x7b40447b447b1e4,0xb7b6b6b7f1df7b6b,0xb6b7b6b2e7b6b7b6,0xe6b7b7b6b47b1e47,0x7b6b7b3e47b447b0,0x7441e144302df744,0x5053b1442b722447,0x4115412010cb7120,0x15541171001155e1,0x2bf90df712113b0e,0x1ac050050e126e1,0xb0fac3b0e1511541,0xcf1df06fe00e1411,0xe11e014416116ce0,0xf42b05051e062e01,0xb2b202b072b20483,0x6415115110a0df42,0x2b0e411400412b56,0x5115110220500544,0xfdf1df8840041561,0x5005111e4111a0d,0x1611b011402dfac1,0x62e16161161e11b1,0x1b0500511cbef1df,0x61e161e18c116101,0xd4b6d1bff1df62e1,0xb8f4b0c4b226d4b6,0xa6d1b4b0cd0f0c6d,0xf0c0ea26d4b2d0f,0xfad0f0cd0f502dfd,0xc2772a702df602d,0xe2a73d27a20c3d22,0x7a220cd0f20c22a1,0x1a6862a0dfa86a2a,0xdf61061012a0dfa1,0x8e0fa502df8a12a0,0xaa1a8128121aa11a,0x1a11802df812ea11,0x5a1a120e123e101,0xa1a010a1a602df05,0x57e101f2e19c0e1a,78708604555822593,0xfa1a4e1e0f119c1a,0xe1a11a11aa1a702d,0xa0df705050e43bf2,0x20e1417882020225,0xf410c1a40c72440e,0x54419c19c74902d,0x140c11a042724050,0xdf149ca0c41a02df,0x6b44bf44a9c41b02,0x2df74226a0df76b,0x505a1a11e2174148,0xf14a1a0101aa1a70,0x1a1e1d02df11c02d,0xd0f2e81b1b5e121e,0x660df808088502df,0xe0c80c8aa0ec0db8,0x28d8289b0c020e80,0xe02df02bec09b9b0,0x880ea0c0c3cdb2b0,0xf1e9bcd9b29b9b2,0x880caad0f0e2b9bd,0x101ea2b82b2b880c,0xfa8af02dfaa88661,0x580801e1802df83,0x8489b8820208805,0x50050014012df8d1,0xc9b40c20ca20220,0x8da4fa4f8d41e188,0xf0660441e8f40df,0x2dfe40df2b0f0f6f,0x62b66002be40df11,0xb6611613b2b21f3b,0x7fe06de0662b62b2,0xdf3b1e68e0e02df0,0xb21f9c1e63b2b212,0xf550df2b9c0669c2,0xc7a0df9c2b2b312d,0xf2b21f2bf0f2b0c0,0x2b2bf0f2b1e1550d,0xfa9b9ba0cf0f2b0c,0xf2b4b112df4b2b12,0x880c0c0aa312df12,0x2b119b9b1129b9b2,0xb1e10c880ca9bd0f,0x505421f9b09b09b9,0xa49b20208a0df9b0,0x9b9b0c80c9b420c2,0x9b9b412df9b404,0x40e29b05b540e045,0x2b1e19b0e483f400,0x12df9b49b9b2b9b4,0x4520f42780df29d2,0x42240e8512df8480,0x2e41e20e84480224,0x2b1e29a0df74c8f7,0xc4aa42240c40c0e4,0xa0220500509b9b00,0xb110c9b9ba880c22,0x9b421f9b1902df19,0x29b9b889b9baa0df,0xf74272442b42b402,0x6b512df3e4226a0d,0x442742742b7446b,0xf4220e72272b0d8f,0x12dfd8fb02df612d,0xf41e2b7227244247,0xf7727244242b981d,0x472270e272426a0d,0x4512df4242bf02df,0xa02df18d11244272,0x44010b02df18d041,0x20ba0df8d05052b,0xb8d40c2a22b48d42,0xe482aa2a480c0e49,0x583f83f2b020f02,0x2b022b2083f2b05,0xc9b420f20f2b2b2,0xf22b0caa83f20c22,0x3f0c22b442b83f83,0x220500508804848,0xf4820ca20c220c88,0x11914821f1e8ca0d,0xe81bc0e10e91199,0xdbecdb11990e1211,0xb32b2b2fd23c9ec9,0x2ecec229090e2a01,0xb812df02e2a80df2,0xb301b3a32020b1b0,0x6d30b1b322db0e81,0x6deb296da80df94b,0x2dfa6d0b1b0b6da2,0xdf6d226d6de4f91,0xc7fdfd6d6d226da8,0xb300226c6ca12df6,0x4b0e07b001b7bd,0xba31b3004b4b0909,0xb1dacac9ec94bac4,0xc2fb12dfc2f4b004,0x4b0b204b24beb24b,0x1df7020020e01b0b,0x6c06c01b1e04b2f,0xe0ccf020eb04b04b,0xb031b770e024b020,0xc0033c08081b8301,0xdf8af8c9b38ce2f3,0x96d6d30b1b322b81,0x2994b4bb12df4b4b,0xb00bc12dfa024beb,0xb26d26d18f4ba1b0,0xe04b1d771e0224b4,0x90396c990300e93,0xe31e03034e020eb,0xd8399034b0d12df,0x88998382b38830e9,0xdfc0f80e9231e983,0x83f1dfd12df88de0,0xf22888d89923990e,0xa0db0db8e12df8c5,0x822f1b1b0ea8a8a,0x8289b8d8a021e808,653]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[yN,y1,y0,y6,y3,ye,y2],[y1,y0,y6,y3,y2,y06,y5],[y00,y1,y0,y6,y3,y2,y5],[y1,yX,y0,y6,y3,y2,y5],[y8,y1,y0,y6,y3,y2,yK,y5],[y1,y0,y6,y3,y2,yK,y5],[y1y,y1,y0,y6,y3,y2,y5],[y8,y1,y0,y6,y3,y2,yb,y5],[y8,y1,y0,yI,y6,y3,y2],[yN,y8,y1,y0,y6,y3,y2],[y3e,y1,y0,y6,y3,y2,yb,y5],[y0o,y1,y0,y6,y3,y2,yb,y5],[y0o,y1,y0,y6,y3,y2,y5],[yj,y1,y0,y6,y3,yb,y5],[y1,y0,y6,y3,yb,y9,y5],[yq,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y2,yb,yh],[y1,y1B,y0,y6,y3,y2,y5],[yj,y1,y0,y5i,y3,y2,y5],[y1,y0,y6,y3,y0b,y2,y5],[yj,y1,y0,y6,y3,y2,y1b],[yj,y1,y0,y6,y3,y2,yh],[y1,y0,y6,y0d,y3,y2],[y1,y0,y6,y3,y07,y2],[y0m,y1,y0,y6,y3,y2,y9,y5],[yO,y1,y0,y6,y3,y2,y9,y5],[yO,y1,y0,y6,y3,y2,y5],[y1,yp,y0,y6,y3,y2,y9,y5],[y1,yp,y0,y6,y3,y2,y5],[yG,y1,y0,y6,y3,y2,y9,y5],[yG,y1,y0,y6,y3,y2,y5],[yk,y1,y0,y6,y3,y2],[y1,y0,y0Z,y6,y3,y2],[y1,y08,y0,y6,y3,y2],[y8,yf,y1,y0,ye,y2,y5],[y8,yf,y1,y0,y3,y0W,y2,y5],[y8,yf,ym,y1,y0,y3,y2,y5],[yf,y1,y0,y3,yM,y2,y5],[yf,y1,yr,y0,y3,yb,y5],[yj,yf,ym,y1,y0,y3,y5],[yf,y1,y0,y3,y01,y2,y5],[yf,ym,y1,y0,y3,y9,y5],[yf,y1,yp,y0,y3,y2,y5],[yf,yG,y1,y0,y3,y2,y5],[y1,y4,y0,y5j,y3,y2,y5],[y1,y4,y0,y3,y5k,y2,y5],[y5l,y1,y4,y0,y3,y2,y5],[y8,y1,y4,y0,y3,y3f,y2,y5],[y1,y4,y0,y3,y3f,y2,y5],[y8,yS,y1,y4,y0,y3,y2,y5],[y8,y0l,y1,y4,y0,y2,y5],[yj,yS,y1,y4,y0,y3,y5],[y1,y4,y0,y3,y5m,y2,y5],[yS,y1,y5n,y4,y0,y3,y2,y5],[yS,y5o,y1,y4,y0,y3,y2,y5],[yS,y1,y4,y0,y3,y3g,y2,y5],[y1,y4,y0,y3,y3g,y2,y5],[yS,y1,y4,y0,y3,y9,y5],[y1,y4,yp,y0,y3,yo,y5],[y5p,y1,y4,y0,y3,y2,y5],[yB,y1,y4,yp,y0,y3,y5],[y1c,y4,y0,y3,y0x,y2,y5],[y1c,y1,y4,y0,y3,y2e,y2,y5],[y1c,y1,y4,y0,y3,y2,y06,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1763 [0xf20b20b1b881b1b8,0xb1b4b51f4b51f884,0xb21b880e4b84b81,0xdb873f2eb8289b2,0x21b88bbbb8eb0ec,0xb0b0338eb89b882,0x98d9933993db0030,0x320331b0b3083933,0x338d38debeb8d9af,0xb0030e01e3eb8d88,0x2df2e0e40df4b002,0x90db02b9900990e0,0x4b4b5e0eb0294b0,0xc81df28fe6f233bb,0x9bbb9beb0db0dbeb,0xb9b2a20e9b292933,0x339beb9b9899beb9,0xdb3000f03300b0b0,0xb0e3f12df9b0e33c,0x2b2b320331b0b309,0x331e9b339b39beb3,0xaadb00db20f33bb,0x29b9b2880ea01b9b,0x5bf9b022df38ff6f,0x22f0e9ba880ea22f,0xb20b20b1e9b122df,0x4b4b51f8c0e9b8c9,0xdf9bda0df4b4b51f,0xf39f29b9b21b8c90,0x4b9bcbf70df6bf48,0xeb0222df22ab4b88,0xb808dbab2ebdb882,0xb96c020300221e0e,0x7c84e0db07c0904,0x2e06f1df007c04b0,0xe3ea0df80e304b4b,0xe23838eb80e3920,0xbebbbf03f07f3388,0x22eb3eb322bbbb7e,0xeb22eb9eb9eb7eb7,0x9229db00ec93990e,0xb0b0939b988a229b,0xbeba91dfaaf94f00,0xbeb3e9b889bbb9be,0x58f17f9b9b322df9,0xb422dfeb4b6d4b6d,0xb21beb70e2323bbb,0xeb9eb9eb90eeb720,0xb0ba3322322dfeb,0x302b0000f30e0a,0xdb02b0900230e0eb,0x1b1e0eb0db94b090,0x32b304b4b0e020e0,0xa0dfeb2e3920e32b,0xb2b3723330feb33e,0xeb77eb20e370e37e,0xeb0ec032b368f0e3,0x8d0e39390e3cb38d,0xb33eb8d8deb98d93,0x331b0b3093890e3e,0x330f70e32b34b320,0xb32b6b2b3223eb2e,0x4b0e36b77eb20e36,0xb3933930f70e36d3,0x3522dfa331b0b33e,0xe36b3622df6b78f,0xb06cfdb236b77eb2,0x70db07db671df0d,0x1e0db0db0db0db22,0xdf4b822df00722df,0x7727724b022dfe12,0x7270e2724bdb1b00,0x922df4b2a1df04b2,0xf1d49f24b7207020,0xd1d22fa1d2271dba,0xd2a1df1daa9d1df1,0xf1ea271d2a22dfa1,0xb22dfaa122df0e22,0x7aa73d27a2772a1b,0xa22a272722a1b1b2,0xf2eb0922a7a27a77,0x2dfc22dfebecebcb,0xebeb04a1dfdb29d2,0xf300e22df81e0,0xe0db990902981f02,0xeb04b0081fdaf2,0x9cb04b4b2e0cf1df,0xb32b0db033ebeb82,0x3398b8b0e32b2b32,0x8b3030b0230e9339,0x31e20f3eb33eb0e3,0x8db00dbeb8eb3923,0xb0399292291b2208,0x8df1df871df800b0,0xdf1e8eb8fa0df1e,0xdff22df01b1b08fa,0xf0232df132df0032,0xc332df3d03dc12d,0xf0432df00c20d0fa,0xe41df6d57f06d81,0xececd0f00c06d06d,0xfd0f0c1e06d06d0c,0x22df422df81f0cd0,0xd81f0c3d3d0c81f6,0xd0f0cd0f0c3d81f3,0xf1da1df41df1d69f,0x2df7c12dfa1d532d,0x1d2a1d1da1d722a1,0x22f22f2ea1b4ca27,0xaa2a7aa0e1b2772a,0x2722a22f3d72a2a7,0x40f040f2202a7a27,0x40fcd040f02040f0,0x632df2040f0220cd,0x40f7020770732df0,0xb1e0eb020cd4b1b0,0x24b2ebeb24bcdcd4,0xe32d8324bcd3e2cd,0xf338cb3bc883801,0xcb3233bb20f33bb2,0xcb0330ecb30cb03,0xe3dcfcb328e37cb,0x2ea0df38030b023a,0x3832df82e382b823,0x3e3832df83220e32,0x223382b38383288,0xb0cb05d8b1ecb0cb,0xcbcb1e283bb3887c,0xb2278b00b0b033a2,0x8bda1df1e3bb78b8,0x38b78b22337f90df,0x5d038b8b38bf12df,0x233aa5e32b2b32b0,0x801e38b0e3030b0,0x32cb3bb85d002e82,0x81a0df00b0b033a2,0x9081e0888b8b8cb8,0x181990e64e07b2e0,0x61e057b7b19932df,0x11338405050600b0,0x9199390e31102320,0x5005011010011e31,76807613583524128,0xb28b9b0e11e81011,0xb405058b9ba19149,0x1e10208b0118b9b9,0x4191949b29299b9b,0x11019b0e0419b49b,0x119ba193428b2bb0,0x1a0e121d60df0e12,0xe2cb9b9b2e181161,0x80e282880e422480,0x82878284c71df88b,72963661686655108,0x801105e19193133,0x2dd5d8507c28b005,0x8b9b4918cbab248b,0xcb9b9b1050541242,0x5e12919811201010,0xf4499221728b0110,0x7440b1df8b73a32d,0x24b32df3e428b772,0xf441b1df8b20f442,0x48b20f08b020f020,0x32df44229b1e48b4,0x6e093e4b32df1e4c,0xe00b060155b19119,0xa44067b7b07b07b5,0xb20f8b8b9c20fa8b,0x20f0a0df8b2b1df8,0xb3e18b20f8b020f0,0x511e3166f13008b8,0x813b6eda103e15]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[y2f,y1c,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,ye,y2z,y5],[y1t,y1,y4,y0,y3,ye,y5],[y0p,y1,y4,y0,y3,y2e,y2,y5],[y8,y0p,y1,y4,y0,y2,y5],[y0p,y1,y4,y0,y3,y2,y06,y5],[y0p,y1,y4,y0,y3,y2,yb,y5],[y1,y0,yP,y3,ye,y2,y5],[yq,y1,y4,y0,ye,y2,y5],[y1,yC,y0,y3,ye,y2,y5],[y1,y4,y0,y01,ye,y2,y5],[y00,ym,y1,y4,y0,y3,y5],[y1,y0,y3,ye,y5q,y2,y5],[y1,y4,y0,y3,y2d,y06,y5],[y00,y2f,y1,y4,y0,y3,y5],[y1,yX,y4,yw,y0,y3,y2,y5],[y1,yX,yw,y0,y3,y2,y5],[y1,yX,y4,y0,y3,y2,yK,y5],[y1,yX,y4,y0,y3,y2,yb,y5],[yV,y1,y4,yw,y0,y3,y2,y5],[yV,y1,yw,y0,y3,y2,y5],[yV,y1,y16,y0,y3,y2,y5],[yV,y1,y4,y0,y3,y2,yK,y5],[yV,y1,y4,y0,y3,y0W,y2,y5],[y1,yw,y0,y3,y2,yK,y5],[y8,y1,y2Y,yw,y0,y3,y2],[y2Z,y8,y1,yw,y0,y3,y2],[y8,y1,yw,y0,y3,y2,yb,y5],[y1,y16,y0,y3,y0W,y2,y5],[y1,y4,yr,y0,y3,yK,y5],[y8,y1,y0,yP,y3,y2,y5],[y8,y1,yC,y0,y3,y2,y5],[y1,y0,yP,y3,y2,yh],[y1,y4,y0,y3,yM,yb,y5],[y1,y4,y0,yM,y2,yh],[y0o,y1,y4,yr,y0,y3,yb,y5],[y0w,y1,y4,y0,y3,yb,y5],[y0w,y1,y4,y0,y3,y5],[y1,y4,yr,y0,y3,yb,yh],[yk,y1,y4,yr,y0,y3,y2],[y1,y4,yp,y0,y3,yb,y5],[yq,y1,y4,y0,y2,yh],[yk,y1,y4,y0,y3,y2,yb],[y1,y1B,yC,y0,y3,y2,y5],[y0T,y1,yC,y0,y3,y2,y5],[y0T,y1,y24,y0,y3,y2,y5],[y0T,y1,y4,y0,y3,y2,y1b],[y0T,y1,y4,y0,y3,y2,y26],[yj,y1,y4,y0,y0f,y2,y5],[y1,yC,y0,y3,y2,y1b],[y1,yC,y0,y3,y2,yh],[ym,y1,y4,y0,y3,y0b,y5],[yj,y25,y1,y4,y0,y3,y2],[yj,ym,y1,y4,y0,y3,yh],[y1,y4,y0,y3,y2,y2V],[yj,yk,y1,y4,y0,y3,y2],[y5r,y1,y4,y0,y3,y2],[y5s,y1,y4,y0,y3,y01,y2,y5],[y5t,y1,y4,y0,y3,y01,y2,y5],[ym,y0m,y1,y4,y0,y3,y9,y5],[ym,yO,y1,y4,y0,y3,y9,y5],[ym,y1,y4,yp,y0,y3,y9,y5],[ym,y1,y4,yp,y0,y3,y5],[ym,yk,y1,y4,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 1731 [0x8861010621d32df,0x1106e160e1611201,0x8010886101063e10,0xbcfd01102e160e16,0x3663393113e39360,0xbb0bbe32dfd32df3,0x9813113e32df3ab9,0x9de183113130e133,0xb0e81e32df1990e1,0x9843883834e1bb1b,0x236b32389e36b233,0x991180e190e813b1,0xe13118a4f3e135e1,0xe13813113113380,0xf186e13133e13913,0xe1320e133811d20d,0xe1f32df11f32df4,0xb113380e13118a4f,0x50aa22ae40df0c,0x1e4b1e1334bcb116,0xe94b9a22cb112df,0xd00a11a1eb4b1911,0x141bb21f0110e4b1,0xb42bb212df02b050,0xcb5ca500a22a0502,0x22a116ed550df65a,0x11df912f0e94b9cb,0xc112fa1ebeb10e9f,0x12f33cbcb2a12f18,0xf550df0e12f110e9,0x42df042df5d9312d,0x300309bdd011991,0x1dd8b10bc10b1dd,0x33dddd00dd10b1dd,0x9cdddd9c11bc11bc,0x70dfdddd5d97a0df,0x59b1150514bb1dd4,0x56121140565121f1,0xb11eb4b1eb1550df,0x119b1a219b1bb9b9,0xdcb6e19190e19293,0xea9b9ba042df1d1,0x242df29b9b288aa0,0x42df19b1122fcb9b,0x1a88a9b9ba9b9b13,0xdf14b0e19b119b1e,0xdf4e14b10b9b1142,0xf33bb1811cb9bf70,0x8b0229b10dd0120,0x107e13113bb118b1,0x1311233119b13101,0x312b13b1e1393f1e,0x9b138e1a9b119291,0xf32b30e19b131139,0x9b2e3a9b339293a0,0x9b432b2b3239b323,0xb2273451df3b5e39,0xf13b13b3b131133,0xb73923442df3b13,0x133d11313eb13113,0x2e1271173d122131,0x233743eb1df1e122,0x42df4340e3111e32,0xdf3b33b22cb40e35,0x3b13b3b131133551,0xb723642df3b1dcf1,0xb71272131133dcfc,0x3542df413113211c,0xe1a2e1dcf11371,0x3443234742df41e1,0x821e84742df882b3,0xf2b28828443830e2,0x28372272b750df93,0x724423750df93f33,0x32bfb1df33883722,0xdf8723724302df42,0x382e31e237233832,0x42df4723842df432,0xe3542df1e3221e39,77181529083797312,0xb3b503b05113b03b,0x3b3d011751df3b05,0xf81f3b03b0442df,0x3f3b0c6b3b3b81f3,0xb3ba0c3b3b642df8,0x32b32b0e3b942df3,0x93f42e38b41e32b4,0xbb19b141413340e3,0xbbba0e102e1bb141,0xdf55f77fc4fbb9b9,0x42df414141441d71,0x9b8bbb322df9bbba,0x14419b11bb19b9b1,0x42df420e41e14114,0x51df87fc42df040b,0x80df422df050544b,0xb43b942df3d03d07,0xdf440c4a40c440e3,0x41e38b8b3346ba42,0x337b836b226b2b0e,0x22b0e6b422482344,0xb837b227b3344002,0xfa0fd42df4a0f337,0x7ba0f227b7b243a0,0xb1e37b7b227b7b6b,0x37b45ddb7ba0f7b7,0x2df4dd3300302703,0xe0b400440a344e4,0xdd0e41e3dddd00dd,0xb220b3344dd45ddb,0x1f42df12b330b610,0x742b101421441634,0x2b052df42b1e41e3,0x22033442b48b48b,0x344152df4dd33003,0xb7b6b7b4007b7b0a,0x7b47b47b7b1e3007,0x5c44542b57b4dd0e,0x1e42dfcb45cd42df,0xf42df145c4451151,0x2b43433152df5c41,0x52df12b418b48b2b,0xb2b37227352df442,0xdf2e6b2442344332,0x342330b6b1b23452,0x32342e326b26b1e2,0x6b36b6b32343236b,0xfc9f372276b26b24,0xe6b244234433c51d,0x2330b6b923552df2,0x42e326b26b1e233d,0x6b2e23436b36b323,0x8d1131e13118d6b2,0x247d8f404e1310e3,0x52df2b40e04400,0x3b006b6b452df6b4,0x2b446b6b4464463b,0x2df733b2b43b0e6b,0xdf43477331e13384,0x1d39caa9c20e3652,0xc1ded1ded3aa33ed,0x9c522dfa309ca0a9,0x9ca9ca9c39c9c33a,0x3a39c3a34342e31e,0x9caa9c09c3a9c3a,0x50044852df752df4,0x52df6b405b540e04,0xc440c3b3b006b6b5,0x51dfd2f246b6b440,0xf43b0e6b622df44e,0x62266060663b652d,0x626623660b633263,0x3266236633663622,0x2e31e2362338b772,0x5112103b12363234,0x13b1952df101513b,0xf118b2490e13b112,0xb2b32b3493420f20,0x503b3b0333e11e32,0xdf0c43b03b3d0500,0x3b1e13b3b0c3bca0,0xbb0f81f11161df0e,0xbca0df3b652df3b3,3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[y1,y4,y0,y5u,y3,y2,y9,y5],[y20,y1,y4,y0,y3,y2,y9,y5],[yG,y0m,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y1a,y3,y2,y9,y5],[y12,y1,y4,y0,y3,y2,y9,y5],[yO,y1,y4,yp,y0,y3,y2,y5],[yG,yO,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y1a,y3,y2,y5],[y1,yp,y0,y3h,y3,y2,y9,y5],[yG,y1,y4,yp,y0,y3,y2,y5],[y1,yp,y0,y3h,y3,y2,y5],[y5v,y1,yp,y0,y3,y2,y5],[yG,y1,y5w,y4,y0,y3,y2,y5],[yG,y5x,y1,y4,y0,y3,y2,y5],[y5y,y1,y4,y0,y3,y2,y5],[yk,y1,y4,y0,y0v,y3,y2],[yk,y0O,y1,y4,y0,y3,y2],[yk,y1,y4,y0,y3,y2,y1n],[yk,y10,y1,y4,y0,y3,y2],[y2W,y1,y08,y4,y0,y3,y2],[y2X,y1,y08,y4,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 421) (nx := stop_x_6) (decHints stop_P 421 [0x1101bba21011682b,0x5065a52df35c1df6,0xf84490dfa52df856,0x8b52dfc22df46c1d,0x51bb91a21511dc19,0xd22df7c1dfa1dc11,0xb52df50dc0c52df3,0x6081f48c1dfdc033,0x4c52df8dc005dc04,0x5e0e22df81e091e0,0x61e053bb19181996,0xb83193ebeb82eba0,0xb2b32b32b2b34418,0x80dfeb3e308b0e32,0x33eb2e323eb32331,0xb8b33238b331e20f,0x5e32b2b32b0dd038,0x8b0e3030b08b33aa,0x96e09848505081e3,0x7b5e0155b1996118,0xf0d52df3e067b7b0,0xc0e0e52df00ad52d,0x2df0a00f0fcc3e0c,0xfaa0ca5e0032dff2,0x443b0c062dfaf52d,0xd52df2e0d52df03b,0xf0f0480df3e0a00,0xc3e0262df0162df,0xdf0e03b443b0caa,0x232df132df0a0048,0x1df03b03b1e0a1e0,0x44e0432df3e0a026,0xca0c9c9c3b443b3b,0xe52df1e03b0e0a0,0x362df03b4e03b001,0x62df3b462df3b1e0,0xa0caa662dfa3b0c5,0x81f0010361df0e0,0x1e09c9c3bb42df0e,0x256653e070dd00dd,0xdd2e0ab62e0244,0xe0dd1e0440632df6,0x426566762df6dd54,0xb61e0dd07b62e024,292178550535]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ ((stop_d_7_9 ++ stop_d_7_10) ++ (stop_d_7_11 ++ stop_d_7_12))))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append (LevelN_append stop_l_7_9 stop_l_7_10) (LevelN_append stop_l_7_11 stop_l_7_12))))
def stop_x_7 := toC16 stop_d_7
set_option maxHeartbeats 0 in
theorem stop_n_7 : 789 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[y1,y4,y1F,y0,y3,y2,y5],[y27,y1,y4,y0,y3,y2,y5],[y1K,y1,y4,y0,y3,y2,y5],[y1,y4,yF,y0,y3,ye,y2,y5],[y8,y1,y4,yF,y0,y3,y2,y5],[y1,y4,y0,y0U,y3,y2,y5],[y1,y4,y0K,y0,y3,y2,y5],[y1,y4,y0,y3,y33,y2,y5],[y03,y1,y4,y0,y3,ye,y2,y5],[y8,y03,y1,y4,y0,y3,y2,y5],[y1,y0q,y0,y3,y2,y5],[y1,y4,y0,y3,yW,y2,y5],[y1,y4,y0,y3,y2,y28,y5],[ya,y4,y0,yg,y3,y2,y5],[ya,y4,y0,y3,y7,y2,y5],[ya,y1,y4,y0,y6,y3,y2,y5],[ya,y1,y0,y6,y3,y2,y5],[yf,ya,y1,y0,y3,y2,y5],[yL,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,yY,y2,y5],[ya,y1,y4,y0,y3,y2,yo,y5],[yB,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,ye,y2,y5],[y8,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,yr,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,yb,y5],[yj,ya,y1,y4,y0,y3,y2,y5],[ym,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,y9,y5],[yy,ya,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,yh],[yD,ya,y1,y4,y0,y3,y2],[y1,y4,y0,yg,y3,y2,yl],[yn,y1,y4,y0,yg,y3,y2],[y1,y4,y0,yg,y6,y3,y2,y5],[y1,y0,yg,y6,y3,y2,y5],[yf,y1,y0,yg,y3,y2,y5],[yL,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,yY,y2,y5],[y1,y4,y0,yg,y3,y2,yo,y5],[yB,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,ye,y2,y5],[y8,y1,y4,y0,yg,y3,y2,y5],[y1,y4,yr,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,y2,yb,y5],[yj,y1,y4,y0,yg,y3,y2,y5],[ym,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,y3,y0x,y2,y5],[y0y,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y1J,yg,y3,y2,y5],[y1,y4,y0,y3,y2,y35,y5],[y0C,y1,y4,y0,yg,y3,y2,y5],[y0C,y1,y4,y0,y3,y2,y5],[y1,y4,y0,yg,y3,y2,y9,y5],[yy,y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,yg,y3,y2,yh],[yD,y1,y4,y0,yg,y3,y2],[y1,y4,y0,yg,y3,y2,y5],[y1,y4,y0,y3,yd,y2,y5],[y1,y4,y0,yd,y2,y5],[y1,y4,y0,y3,y2,y2a,y5],[yc,y1,y4,y0,y6,y3,y2,y5],[yc,y1,y0,y6,y3,y2,y5],[yc,yf,y1,y0,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 4798 [0x3005b8005b31e0,0x6c0e07020603008,0x31b6c007722002c0,0x203020236c072202,0x93bd309f3934e020,0xb30b60022434823,0x237303602382e300,0x5b802202c036c60,0x70e21b0cc05bdd1e,0xf1f8a3f65f962e02,0x1e0b002248472296,0x800dd0700cc0e0,0x700cc0e07020606,0x720202022cc07722,0x782632f861e02cc0,0xcc0b0267200b0b02,0xa1e06100b0b0700b,0xf166bd1902122009,0x214161210e066f1,0xa06063e00b10b10,0x2060060e06010010,0x707202a021020d07,76586970466885121,76666841541435681,0x861b6606060ea6a6,0x11938631b820201b,0x30f1f1601014f369,0x60ea8a6a11a14610,0x600b0b028d82668,0xbd61008c0e29b060,0x8aa02f613f001006,0x6a600b0b029b9b26,0xb9b8c9b69b1e60ea,0x19b619119332f639,0x713fe066a68aa11a,0x2b82b02ce01b9e07,0x24f0e092e027828,0x27727e040e0209,0xe01b0e071afe0f8f,0xe033f090200fe072,0x2e35e020e040e090,0xb1f0023731e0238,0xbe097e079e090afe,0x2e0c0f0592f110d5,0x5715022e01771c0f,0xe040e021e00d0017,0x366aa1e02c2e01b4,0x2150102359119388,0xa811b11ba1841030,0xb881b0505a66ae0f,0x1b89b0e585820201,0xb25100b0b028d828,0xb05005259b001002,0x9b21b855008c0e29,0x2b366aa00b0b029b,0x1c9bc192f1bc939b,0xa9b18c19ba19b9b1,0xb9b8cbcbca66a01f,0xc225b9b8c58858c9,0x5bfb5b00f5bfb5b6,0x25bfb6c225b72c0f,0xf6e272721b6c7277,0x22772c0f86f96fc0,0xcb3f6c2277226c6c,0xb5356565651e2726,0x955b5055b555b555,0x34f3fb65fb151565,0x10551153a2ffd23f,0x11fd1fd44f125012,0x150f55bd1150f5ed,0xd1131342f195011b,0x150f5c3f155b5b5e,0x45412550f1550f15,0x10b51b0b85f10521,0xb5bab5b1e12c075f,0x45b45ba1f5bfb5b8,0x45b5bab5b5b45b5b,0xab5b445b0ab5b5b0,0x4ab8b8b43fab8bfb,0xab042ab042eab4ab,0xe4b2fab1e41eab2,0x4ab2ab00e480f4ab,0xe4944ab0e4abab4,0xb0e5b4ab0e4ab449,0xb800ab0b40b402ea,0x30e00f2b0e0fb03f,0xfb03fb60fb3fb2e,0x3082e0362f052f8,0x8382e30e5b1e0808,0x2b0d3f663f030360,0x60e3f364f32e02b0,0xbfb00660a5f0395f,0x5b5595b50e0fb05f,0xb60fb5fb51cfb595,0xb6f0a6f74f0fb05f,0x29f019f2e050fd03,0xf055b5f3350f51e0,0xfaf3c6f3fcf5063,0x5d6f50f55b5b5036,0x50f0550f6050f50f,0xc5f00de0df0e0505,0x322ab1b037b80660,0x3c34f92e01b06c22,0xb1b0b6c02abab29,0x8806cdbabdb20ab,0x30ab6c3c74f0505,0x5eab36cab1e36c6c,0xfab51eab73f84f00,0x6c6ab62c02eab5e6,0xf3c33c3cdbab6c0,0x3f39339ff6f3c3c0,0x3c343f3c23933c32,0x1b34c1b3c6c232ab,0xcdb52f3c2b723cab,0xf3c33cdbabdb3c33,0xbabdb3cdb33cdba6,0x30e6c3cabdb3c6cd,0x6cf17f3394f307f3,0xab6c36c6c3ab49f3,0xab59f2eab37cfab3,0xc3ab379f3ab69fab,0x1eabef0dfab389f6,0x6c1e06b0dfad6c6c,0xc06c6c030fd03c6c,0x30e0ccad5d1e06c6,0x8bad73a3ad3a2f3a,0x1b0b6c6c007ad8b3,0x5d62f002c02c00b3,0x5d0ad5db6f0300ad,0xf2e32c006c0e05d0,0x3f5f3036c0e5f3d5,0xc6c02c036c6c0b4f,0xf0353e01b3325306,0x35003cab35b53080,0x7b30360ab3ab353,0x3ab2e3001b033223,0x3033020331b0b302,0xab3ab0e3030ab6c3,0xa0fd0e2ab07b80e3,0x1521aba9c5911900,0x16c01abab1a9cfd2,0x5fdfd0880a0ab11b,0xe5050fdabab6c050,0xefd00fd3ab3fdab0,0xb07b80660abfdab0,0xf44fa001b06c0e2a,0xab5bab52abab2a04,0x6c006fab04f22522,0x806cab20ab0b1b0b,0x505bab504f19f08,0xcab6cabab6cc4fab,0x3ab327f3eab0ab06,0xc99f5ab5abd4f37f,0x6c6ab62c0ab00ab6,0xab18b7b0dfab2510,0xf3abab50055b5ab2,0x60e05aba9f53ab47,0x1b06c0e2ab07b806,0x16c01abab1a11a00,0xdf29f088020ab11b,0xb0ab06cabab6c7b0,0x3ab6cab16fe4faba,0x19331ba3396f8338,0x311b133134163391,0x3563f3052e36e0fa,0x7f384f11f11f05b,0x57f0e535330ab033,0xb510360ab367f3e3,0xf0359590011c335,0x33b9fab305b5308,0x360ab377f0e3556c,0x8ca3386f9b332b30,0x13411c931bd13933,0xb0e3601fa318c133,0xf373f2b2b33b5f32,0x7b1e387f53353394,0x3321530fab332233,0x3110e30105b3580f,0xf1332133b2fab31,0x5b3580f30522313,0xc9f3ab0ab2b2e33b,0x33533abab0e36c30,0x881e3ab30360ab35,0xf9d8bbb9d2729dbb,0xd2442bb9d42fbba1,0x29d0e49d297fd9f9,0x5059dc6f9d889d7,0xbd5f6cf17fab9d9d,0xab387f57fab0ab0a,0x567f5a7fd2f2eab3,0x66033f4f811dfb7f,0x352530037335b530,0x5fab305b53080f0,0x309d35335336c033,0x372332b32c0336c6,0x337233445e36b6b3,0xb2b2e32b72336b6b,0x3e4f27f3349f3ab2,0xdfd1fab33ab3ab2e,0xdab0abab05005b11,0xb80660335abc7f59,0xb0fabd1f0e2abab7,0xf21abab141143b3b,0xb883b22ab1b0f1d1,0x5fababd1fd1ffaf3,0x7fabd11dfab3ab3e,0xadc272dcadcdcabd,0x49dc1c3f1dc9668b,0xc5bdc571dc0e4dc1,0x9ff11dfdc5b1541d,0xc64f67adc141dcae,0x5dcdcd6f50fdc6d,0xfd4ff5f79fdcdc05,0xd11dfd2fab0ab016,0xeab5ab5e7f367f3,0xb25106605550f50f,0x55b5ab2ab145cfa,0xb3abf3f30abab050,0xba7b72f066055dca,0x9119668ba5cf0e2a,0xcfa21abab4ab5cf1,0x672fe3f62aab1415,0xb4fabab5cf50f50f,0xfab5ab5aba7fabab,0x5b5b0b55b5b5ab50,0x1b0b5bfd5b5b3f6c,0xb5955b550f595663,0xb5b6a575b5b545b5,0x65f9fa5b5b0b51b0,0xf55635b595f0e65,0xb655b65656555b55,0xdfd536cfd89f6c35,0x6c66fd6cfd6cfd5f,0x63d7f3811df35335,0x6c4d650f550f56c3,0x21df4d66006c666c,0x4d04d00652c4d004,0x560605b6c63063e0,0xd025724d4d004d4d,0x4d550f5950e02c04,0x3e024d4d544d2595,0x4d550f05004d5a5f,0x2c0ef0dfab005050,0x5335ab0ab050fd03,0xe0ab550f5ab3f4f3,0x6fe026f02fe0fb3,0x3b2b0af3b1e605b,0x40e070e060e064e,0x609fe062e01e67e,0x721df7e065e0fbae,0x2b83b1e605b02fe0,0xf0e020e060e0a03b,0xb82e082e01e6008c,0x1b002001b0089e0f,0xe080804b08080200,0x221e01b1b1e07b1,0xe08b029921df090e,0x3be1f83b61af862,0x2f3c2b0f8f06081e,0xb00f00f000f03c85,0x4b04b3af0802af2,0x1df0026f0e02b02b,0xb2b84b0e03c3c872,0x4c804b4b082b82b4,0x4b15f094b1b02820,0x2b36f022b90e21df,0xb201b01b02020f7f,0x8e1f8e1f4b4af84,0xf4b09cf4b4b231df,0x4b46f4b0e1f4b5a,0xe076f6e04b4b06af,0xf0cc04fe062f06f,0xa2e082b82b82b81,0xe08b0e070e07af0e,0xf0008f10f56f10f7,0xcc080076f088e0f8,0x3b8e1f3b689b0df6,0x307b3e084e032e0,0x800f8f2e08b0202b,0x807b086065e087e0,0x211e0a9c091091e,0xe1f83b064e04010e,9535548423462971,0x7b003b03b1e0801b,0x2200b31df0a3e80,0xe0221e035f800440,0xf8fccf686e1fbcf4,0xb83b03b2e06084e0,0xaf68b03b3e020183,0xb3e083e084e063b8,0x210010a83b07b003,0x3b3b18f2e08b3b00,0x3060fb360e36360,0xe6880808a6a8866,0x3699af1611c91e68,0x14619905b160101c,0x3b28f83b6686a11a,0x838f82b060060660,0xf3b681c62b66002b,0xe363606603b2b48,0x662b9ba6a2b2b1e6,0x611c96103f169668,0x3b03b03b66a11a14,0xaf3b803b3b0e33b3,0x3b28b2b2b3b03b0a,0x658f3b3b2b3b3b82,0x7b06603b3b63b68f,0x3b3b131130e3b83b,0xf0e89de1f3b21121,0xaf0805b0fb85b8a1,0x1e80802bb2bb0e80,0x8bb78f8bb0e3b83b,0x85b0807882448872,0x6cafbaf28820205b,0x66082b8eafdaf68,0x8e41df82b05b005b,0x41df2b2b3b3b002b,0x62b08862b051df6f,0x2b0e32b32b002b0e,0x3b2b2b8826b26b1e,0x44232b151df33b88,0x51df251df26b6b22,0x80fb3b3b0e03b3b3,72122618526019643,0x63b451df6fb3b3b0,0x83e3b83b06603b3b,0x43b80e3b7b23b20e,0x51df0e3b213b3b11,0x83b3b651df211215,0xe015f05fe063f2e0,0x101c0603f116605f,0x1e1062e01151df8,0x751df41e0722e060,0x212600961e061be0,0x10e0965b1668c100,0xb10b1002141612,4510610638501438,0x921df060060e0601,0x60102b7af0e21df,0x19af161e010b31df,0x1e1011012b78f166,0x9e02b00110601610,0xb7e0851df3b0e02b,0x403b3b807b3b2b83,0xe03b1e01063e01e6,0x5fe036f0afe00e64,0xe055f03b483b1e60,0x6006090e0901e62,0x3b5b3b2b03fe041e,0x2e06060e01e6203b,0x3b802b4e02b5e02b,0xb3b00e67e03b0606,0x2423b0023b1e05,0xb9623b5b4fb3b6b4,0x61b0b462e0960e43,0x2b02b1e02c0400b,0x41e03b003b0606,0x408b8b0f7f8b08cf,0x4461e08b3b044060,0x660551df3b0e43b6,0x604064603b664660,0xfba51df4e664f606,0xa2a56f5af6606060,0xaf6dc808018fbcf2,0x911982b82b651dfb,0xc51dfb51df61461,0xb0e6a11a06041601,0x600606601e63b63,0x62612b3b83b03b8,0x6600e63b463b0010,0x2a08fe1f3e6e3f60,0x93bcaf67b3be1f2a,0x63b6a11a13b61911,0x60606695f661e01e,0x6006606060600e,0x8f046ff8f0d51df6,0x60700b0600b0f8ff,0x5b660603b0f8f060,0x63b251dfeaf3b2e6,0x466076900e6092e,0xe01e6a00b60b0a66,0xa5f7e0606fe01e60,0xe604d02fe06afee0,0xe0908351df8e1f1,0xe01e60040e020906,0x6fe076f05fe0fb3,0x2e03b2b83b1e605b,0x7e040e0209060e09,0xb50b5654e06001e6,0x5b5fb55b900f656f,0x565995b5055b51c9,0xe51df0bfb65fb151,0x61df061df0bf51df,0x1c90b1261df10b91,0xb361df125012105,0x461df11c90b110b1,0xc58c101991c9a8f1,0x1ed1761df661df11,0x61df11c95b5b5ed1,0x1c11c9961df11c98,0x61f1c10b9a61df0b,0xdf105214541250bf,0xd61df10b51b0bc61,0x5b0b5bfb0b1e12c0,0xfb5b00f00f5bfbfb,0xb5bfb5bfb5b1c5b,0xe61df0bfb61f0bfb,0x71df071df0bf61df,0xb371df0b271df0b1,0xe0b571df0b471df0,0x771dfa8f671df1c1,0xfa71df971df871df,0xdf61f0b0b61fb71d,0x1dfe71dfd71dfc71,0x1f0b081df0b61ff7,0x61f0b0b61f181df6,0xf5bfb5b8b5b7b5b,0x5b5b45b5b45b45b0,0xb07b5b5b045b5b7b,0x1bf7b8bfb7b5b445,0xb40e7b47b47b8b8b,0xb27b0427b048b7b7,0x2bf7b0e47b1e41e7,0x447b55f46b40427b,0x4490e4947b447b7b,0x2e7b0e5b47b0e47b,0xdbab807b0b40b40,0xe01b0822db227b1b,0xe51df891b1b82255,0x27b7b20d988e61df,0x7bdb207b0b1b0b80,0x5b7b531f008ccdb,0xc80807bccecf7b05,0x5e7b9cc7b90e7bc,0x7b90b0b7b7bb8f80,0xb82f02e7b9581df,0xc3cdb7bcc0cc0b7b,0xdb27b1bdb76f3c83,0xff51df3c3c994c82,0xdb2d93c93cdbf61d,0x2db27b3cdb1bf3c2,0x23c7b1bdb4c1b3c8,0xcdb0e31f3c83cdb7,0x9db3c93bf3cdb7b3,0xdb3cccdb7bdb3cdb,0x2b4bf89cccc83c7b,0xdf2b981df87b9c8f,0x97bcc8cc87b7ba81,0x81df2e7b9b81df7b,0x5bf97bd81df7b7bc,0xb7bf7b96bfcc97b9,0xd5d00cc8cc8001e7,0x61dfadada80e06ca,0x780da0ead8071df0,0xcc0b007ad8b88bad,0x2c0ad00b0b1b0b,0xc0cc03ccc8cc00cc,0x5d1e0cccc0cccc0c,0x5d05d05decf1e0ad,0xb82bad00cc0e05d0,0xdf00b0b082b82b82,0x1df470df191df470,0xb082f00bcc0b029,11]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[yc,yL,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,yY,y2,y5],[yc,y1,y4,y0,y3,y2,yo,y5],[yc,yB,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,ye,y2,y5],[y8,yc,y1,y4,y0,y3,y2,y5],[yc,y1,y4,yr,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y2,yb,y5],[yj,yc,y1,y4,y0,y3,y2,y5],[yc,ym,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y2,y9,y5],[yy,yc,y1,y4,y0,y3,y2,y5],[yc,y1,y4,y0,y3,y2,yh],[yD,yc,y1,y4,y0,y3,y2],[y1,y0B,y0,y3,y2,y5],[y1,y4,y0,y3,y05,y2,y5],[y1,y4,y0,y3,y2,y1x,y5],[yi,y4,y0,y3,y7,y2,y5],[yv,yi,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,yl],[yi,yn,y1,y4,y0,y3,y2],[yi,y1,y4,y0,y6,y3,y2,y5],[yi,y1,y0,y6,y3,y2,y5],[yf,yi,y1,y0,y3,y2,y5],[yL,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,yY,y2,y5],[yi,y1,y4,y0,y3,y2,yo,y5],[yB,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,ye,y2,y5],[y8,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,yr,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,yb,y5],[yj,yi,y1,y4,y0,y3,y2,y5],[ym,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,y9,y5],[yy,yi,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,yh],[yD,yi,y1,y4,y0,y3,y2],[y1,y4,y0,y3,y7,y2,yl],[yn,y1,y4,y0,y3,y7,y2],[y1,y4,y0,y6,y3,y7,y2,y5],[y1,y0,y6,y3,y7,y2,y5],[yf,y1,y0,y3,y7,y2,y5],[yL,y1,y4,y0,y3,y7,y2,y5],[y1,y4,y0,y3,y7,y2,yo,y5],[yB,y1,y4,y0,y3,y7,y2,y5],[y8,y1,y4,y0,y7,y2,y5],[y1,y4,yz,y0,y3,y7,y2,y5],[y1,y4,yz,y0,y3,y2,y5],[yt,y1,y4,y0,y3,y7,y2,y5],[yt,y1,y4,y0,y3,y2,y5],[y1,y4,yr,y0,y3,y7,y2,y5],[y1,y4,y0,y3,y7,y2,yb,y5],[yj,y1,y4,y0,y3,y7,y2,y5],[ym,y1,y4,y0,y3,y7,y2,y5],[y1,y4,y0,y7,y2,y9,y5],[y1,y4,y0,y3,y0u,y7,y2,y5],[y1,y4,y0,y3,y2,y36,y5],[y0g,y1,y4,y0,y3,y7,y2,y5],[y0g,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y7,y2,yu],[yH,y1,y4,y0,y3,y7,y2],[y1,y4,y0,y2b,y3,y2,y5],[y1,y4,y0n,y0,y3,y2,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 4720 [0x1df830e0220330e0,0xb7b20d388171df16,0x5207b0b1b0b8027,0x9b0df9003c7b7b50,0x300b0b01e7b97b,0xb7b2b8807b07bcc3,0x220fd87bcc0b0b7,0xc5a981261df1890e,0x7b1a9c8215217ba9,0x8a07b11b18017b,0x909087b7bcc05058,0xcc0087b7b87b7b0e,0x7b0ab800b0b02e7b,0x361df8a001b080e2,0x7b47b824a88471df,0x225227b5b7b5227b,0xb1b0b80391df7b8,0x5058008cc7b207b,0xb07b0cc7b87b7bcc,0x97b8bf87b7b883e7,0x7b007bcc591df97b,0x2150cc0b7b0b82f0,0xb8217b5b7b58b7b8,0x1571df18a0e0220a,0x217b7b8b7b818ba8,0x7b5005207b11b180,0x97b691df987b80e,0xb7bcc800800b0b0e,0x7b9bf87b7b07b087,0xf18966a88a337bcc,0x50100e91c981461d,0x1b18a18411c385b1,0x505b353663e0fa81,0x884bf0e811f66f30,0xabf80e98987b07b0,0xb07bbbf87b81c82b,0x7b2b050050e600b0,0x8899cc02b7ba91df,0xb0b07b2bb91df7b,0xf12b966a9b9ba330,0x12ba14411c92b1a8,0xe2b366301fa2b18c,0x8892b2bc8f2bb8f1,0x7b331c1c2bc91df9,0xb3bf41df7b2b7b22,0x1f32b1871df12b33,0xb130f12b217b7b17,0xb2b33b3b30505227,0xcc7b0d91df7b7b07,0x1df92b0e7b2b7b7b,0x800b0b07b7b97be9,0xbb9d87bf91df0e7b,0xdf661df8bb88bb22,0x728844824bb88971,0x8827885b85080225,0x505b8589d8872884,0x1df87b89d870df80,0x91df87b07b07b898,0xdf0a1df2e7b87b8c,0xb8cbf2a1df9891a1,0x558f2b2b00b0b082,0xb7b4a1df7b2b0500,0x2b5a1df97b7bcc02,0xf02b0bcc0b2b0889,0xb32b2b6b226b3382,0x32b2ba71df761df2,0x722b0e6b2b224424,0xdf2b7b2b2b32b2b3,0x7b2babf887b2ba81,0x157a1dfdbf0e7b88,0x80105b7b555f7b82,0xf1883b3b7b227bab,0xbf7b8160f481b71d,0x7b1b0f182217b7b2,0x5b57b0a1f07b522,0x7b8a1df987b07b7b,0x3b3b800b0b07b7b9,0x7b87b7b87b7bd1f8,0xdc7baa1df7b9a1df,0x61df1dc966a22adc,0xc5bdc5144149dc18,0xdfba1dfdc5b1541d,0x6dc7adc141dcaca1,0x5bdc5dcdc160df6,0xdcdcea1dfda1df05,0xb09bf8bf191df5bf,0x2b9a1df0a1df7b07,0x1c1c0e7b97b982b8,0x72f7b25100b0b099,0xb050055b57b27b14,0x9dc7b2b7b87b07b7,0xa22aab72f00b0b09,0x72f1961df172f966,0xb14172fa17b7b149,0x7b5cf72f6672f2a7,0x1a1df7b7b291df7b,0xb5b57b1c7b97b97b,0x60b0b5b5cc5b0b55,0xb5a61df1c5b5990e,0x5b545b5b51c95b95,0xb51b0b5b0ba575b,0x50b565fa1dfa5b5b,0x659559360df1e65b,0xfcc5b655b0b5b565,0xccc0b6bfcc0b0b1d,0xbcc0bcc0b90bcc9c,0xbff91df91c1c91e0,0xd0b0bedaa1dfdbfc,0xbedcc4d61c91c9e,0x1b1df4d6600ed0b,0xe04d04d00652c4d0,0x4d560605bcc66063,0xd5992e02524d004d,0x51c94d94d50bf1c4,0x4d51e024d4d544d2,0x5059509c20df1e0,0x7b97b82f07bf7b0,0xf87b91c897b07b09,0xc1e07b91c97b7a1d,0xf0e0702060603c03,0x2021b07207002b1d,0x1df6070070202020,0x660277264b1df3b,0x207065b1df602672,0x9300100306032e02,0x60060e0601006100,0xb1df07b1df6b1df0,0xf023002100301038,0x3bd11631e0109b1d,0xab1df1935b11b163,0x1df0e1611e011013,0x16061cb1df6610bb,0xb10b1002161412,0x6000f09d2e0110e,0xb0023b003b003b06,0xc0db1df0041e05b3,0x607c07c8b0eb1df7,0x23b0027c003b07c0,0xe4fb1df3b64461e0,0x23b5b0e4fb3b3b0,0x96449643b6446066,0x1e61e040646043b,0x90fb7e00b60b60e,0x1df7e01c3e09092e,0x1c1df336301fe00c,0x3b3ebf3066f3e03,0x6633c1df63062e,0xf0e6306600e6ee06,0x600e601e60e0331,0x9303905b6360060,0x5c1df4c1df2e0606,0xc1df0306036c1df0,0x1df2e31e08c1df07,0x63630360ac1df39c,0xb1df6e0660603660,0xe060e05b001b2e02,0xb02fe070e040e060,0xc1df6e0fb0061e0f,0x2bcc1df3b1e6ce0b,0x2fe062e01e63e03b,0x60e05b002c2e070,0x20e0db1df0e0a0e,0xf4e061e0fbee06ce,0xc1df3b1e68e0dc1d,0x2001b1e01e63b2be,0x96c6c0ab01b00200,0xf8e0207c0906b1df,0x3034e04c1df2e031,0xc33e07c07c0307c0,0x1e03b7c7c3b3fbf7,0x6f00f00b1f060b1f,0xd1df00f00f3c3c37,0xf07b1df3906b0df0,0xf0eb1df00f209300,0x3201b01b02027c00,0x1f02b0e31f00f03c,0x5c1df4b0c1df0303,0xbc1df0e02b07c0,0x1d1df2e30e0dc1df,0x2d1df7c3034b07c3,0xf4b4b3d1df01e7c3,0xb07c35d1df304d1d,0x4b07d1df036d1df4,0xe000f3e039f1e04b,0xe08b1df0e06c01f,0xecfbe070e08b0e0a,0xdf2e38e06c1df1e0,0x1df31e09d1df38d1,0x7e0b1f00bd1df3ad,0x3fb035e02031b03,0x6e03b37c2e30000f,0x7c03030301b0e02,0xe030030e03034e02,0x1e09019fd0a0e023,0x4e0107c0a9c1e021,0x7c3031e07c3e0608,0x7c3b0600e2f37c30,0xab01b0e026e03b7c,0x1e0207c0a09b1df0,0x86e0cd1df7c1e022,0x7c4e0fb7c07c1df0,0xf7c003b03b1e07c0,0xfd1dfe8f37c3dd1d,0xe0b1f0e1df37c37c,0x18b03b1e060b1f4,0x33b1e1df303b4e02,0xe028e033b2e1df3,0xe0103b0a010ab01b,0x3b007c008c1df084,0x3b3b4e1df1cf3b00,0x1ba333b1df833630,0x3134150f33911933,0x1f360301e3633a11,0x2cf9e307c0336603,0x311c3300103603b3,0x30fb630e0339095b,0xdf2e300336e1df7c,0x9b336303603b37e1,0xd139338ca334b1df,0x33a11313411c931b,0x6e366331c1df3636,72919045076300603,0x3110e3213030fb33,0x1132133fb1df3b31,0x33b330fb33b03032,0x8e1df37c03b3b0e,0x603b4e33b7c0e303,0x2a1fbb881e33b303,0xfbb9d9d8bbba1f27,0xa1f2442bba1fab1d,0x9d2442b11df9e1df,0xb05b9c1dfebf89d8,0xd1dfec1dfcc1df05,0x33b37c07c08d1df1,0x2cf33cfae1df0e3b,0x334cfde1dfce1df3,0x35b337330030660,0xf7c30fb5b30e0330,0x30a1f4e30033fe1d,0xb3372332b3003366,0x36b37233445e36b6,0xdf332b2b0e32b332,0xb3b333b0e31cfdd1,0x3b7c03b003b97f3,0xe33b0f1df3a1f3b,0xf7c3b0e21e3b0660,0x3b3b14113bab3bb0,0xc1df3b80e3b21121,0x33b39d1df7c3b3ba,0xa667c3b3b1f1df3b,0x19119dc68ba62726,73207709089293382,0x6a11a3f1df2f1df6,0xe63c1df66160df0e,0xad1df5d1df660600,0x7c07c04e1dffd1df,0xf32cf31f1dfae1df,0x33663b63b3634f1d,0x6261463b0010660,0xf1df303b7c060060,0xa6606603363b33b5,0xdf169ab68ba60e26,0x216643b614961bb1,0xf7c1e672f0e6a11a,0x3b33b3cf3b7cbd1d,0xfb1f600b06600e63,0x5b631b0b60605b1d,0xc96360cb1df66390,0xb00b6a0766046601,0x60df0e60631e0a60,0x6006060600e6033,0x3b1f06d1dfb1f0e,0xe360603b0b1f0306,0x36363633b3de1df2,0x9e0606fe01e60e06,0xe060904d002c2e07,0xdf7e020e040e090,0xe07d1df4e061e0c2,0xe063637c34cf2e38,0x6f1dfde063e0fb2,0xf057f1df116505fe,0x14419f1df2e08f1d,0x165af1df15062e0,0x40e070bf1df063e,0xf600fe02c2e01b4e,0xe02c0e01b6e0cf1d,0xdf1dfae0a3e0fb8,0xf05ef1df0e6501fe,0x2df2002df2e0ff1d,0x2df650602202df10,0x402df0e02026530,0x9093e0fb20074f3e,0x1b0090292024e00e,0xe020202001b00200,0x800602df502df0d3,0xdf029702df121692,0x1e012212023e0802,0x20200d220ac0602,0x3c0a6f3c20e01b1e,0x20902df3c0c1df0,0x2e93c4b93c9a02df,0xdf006f1df0e03c02,0xb02df0e2d90e0df1,98812022820449785,0xdf2f02dfe02df00f,0x904b4b02112df012,0x12df9212dfc0f22d,0xe2512df020412df3,0xb0712df22612df03,0x2d9812df2d93c3c4,0x2df0222d092d4b92,0x2020b12dfa12df91,0xdf01b04c1bc12df0,0xfe02d6e022072d12,0xb0daee0a3e0b6f07,0xf12df0ae12dfcbc,0x8b8b122df022df2e,0xdfcba0ad2e0222df,0x71e00d00cb0da322,0x2c2e01b4e08b0e0,0x2039119002d025e,0x1e01221422df023e,0x32b2b3e024e03003,0xe020200d220ac800,0xa0019f0020e01b1,0x1e01b0021e01027e,0x622df522df400101,0x22df22722df42800,0x191922922df24048,0x1e0a22df20020204,0x23e020e01b3e022,0xf1198b18b1012e06,89511247674978861,0x23e010029f3e08b,0x800c22df18b0013e,0xe1d22df11018b1,0x65b120e01b1e0101,0x15bf22df2b1e22df,0x6132dfbc1032dfcb,0xfba8f1103f15b10e,0x1332df1232df11fb,0x2b6b5f2b6bc6bc2e,0x12b611c1c61c1df6,0xbcef1df617f1df16,0x12dfbcb02df502df,0xc522df1bc11bc2be,0x1432df2bbc11bc1b,0xdf632df532df103f,0x11bc12b832df1732,0x32df11932df3e1bc,0xe0590900fb501e1a,0xdf1e0b32df55e052,0x595b0e56954e0c02,0x551e0605015451c0,0xdf0553e0432df52b,0x32df1e0505055c32,0x5b51e0e32df0e0d,0x505005005905b50,0x1df008f1df0e0505,0x7042df2f32df00ff,0x2df0251b142df00,0xfd03f12df0d02df6,0xe0c22df0622df050,0x2df25955b5fb5954,0xdf6002342df45424,0x542df00b51b0b442,0x2df35bd350f352c0,0x50f50360742df364,0x6050f0550f6050f5,0xb5593e0fb0592e06,0x50154550f056955f,0xe9092e051e060,0x5532df552e0e02df,0x842df053e05732df,0xe0942df1e0505055,0x91c01c05b5a42df0,0x2e02528005bfcf59,0x95b5fb1c771df599,0x2df454b42df2591c,0x51b0bd42df6002c4,0xf51e02c0e42df00b,0x5950966f00500fc,0x2df009f1df0e05,0x898022df0f02df80,0xc1c81c91e0808090,0xf8f42df91c632df1,0x91c91c906608052d,0x3050506601c091c6,0x2df12021130e13b3,0x2112122df2101015,0x6911252df1194112,0x352df51001001251,0x42df11312b011011,0x2df0e128e1452dff,0xfc6f20e130f1e155,0xfb450ebb9dbb4eb,0xb012df102df40405,0x32df420202bb2bb8,0x452df8a1f8642df8,0x4652df449d40e141,0x244752df41916494,0x485080852df45244,0x4472952df1e42040,0xa52df24050050110,0x32df141694110042,0x2df5400300445393,0x34330041614044b5,0x112df202df40e32b,0xf32b48b426b26b8b,0x52df41052df3151d,0x472d52df1e42b41c,0x72e52df0e6b4221e,0x9410120fb510e015,82496980727815953,0x11011062df510010,0x2113b0e13b3bfaf0,0xdf160f2112222df2,0x2e1c52df11811742,0xc20e1b0f8e1162df,0x1df6dc6d6fdc622f,0xdf5bdc13b614463c,0x2362df65b11fb262,0x2fc302df21af1df1,0x1fc2322dffc812df,0xd22df12922df2121,0x11c32df2112211fc,0xdf14652df41842df,0xf11562df462df162,0xdf12112662df332d,0xfb121862df112762,0x1962df11215b1177,0x50055e1661a62df1,0x62df50e023e092e0,0x62dfc62df5155e0b,0xb559d52df150055d,0xe5762df15055659f,0x54e06050e040500,0xbfe020e0e62df3e,0x41611605fe0912df,0xe0f62df2e080f014,0xe041e060e0601e11,0xb0e569515152e09c,0x51e06050e020595,0x5152e0a12df5e050,0xe5862df150541500,0x72df0e046e0500,0x2521002590e05b50,0x2df145172df14500,0x412e0955b5459527,0x51e02c0400b51b0b,0x41e050050505050,0x8b0b12df20402df0,0x51151e0102050102,0x15011010e4552df1,0x616104054104154,0xfbe063e0de0df3e,0x16507fe0c12df007,0x2e0d32df05932df1,0x15062e01441942df,0xbf1df060165962df,0x2c2e040e0e62df0,0xe0cf1df67e041f4e,0xae0a3e0c5f8e01b0,0xdf116501fe0d12df,0x2df2e0e32df05a32,0x601e52df952df1a4,0xe020165a62df150,0xc5e6fb3e600072df,0x72df88ce60696061,0x260626068472df83,0x689b0df89b0df1e6,0x2e682b82b4e65b2e,0x62640e62690e6069,0x9300fe6060b60b60,0x30e6331e63036606,0x231b6067626038e6,0xdfe2f672df572df3,0x872dfe2f36633772,0x35b631e6972dfe2f,0x3266346239303639,0x3363633060b30b60,0x36363b72df3a72df,267955615286]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[y1,y4,y0,y3,y2,y38,y5],[yv,y1,y4,y0,y6,y3,y2,y5],[yv,y1,y0,y6,y3,y2,y5],[yv,yf,y1,y0,y3,y2,y5],[yv,yL,y1,y4,y0,y3,y2,y5],[yv,y1,y4,y0,y3,y2,yo,y5],[yv,yB,y1,y4,y0,y3,y2,y5],[yv,y1,y4,yr,y0,y3,y2,y5],[yv,y1,y4,y0,y3,y2,yb,y5],[yj,yv,y1,y4,y0,y3,y2,y5],[yv,ym,y1,y4,y0,y3,y2,y5],[y1,y18,y0,y3,y2,y5],[y1,y4,y0,y1z,y3,y2,y5],[y1A,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,yT,y2,y5],[y1,y4,y0,yT,y2,y5],[yf,y0z,y1,y0,y3,y2,y5],[y0z,y1,y4,y0,y3,ye,y2,y5],[y8,y0z,y1,y4,y0,y3,y2,y5],[y0z,y1,y4,y0,y3,y2,yh],[y1,y4,y0,y3,y2,yE,yl],[yn,y1,y4,y0,y3,y2,yE],[y1,y0,y6,y3,y2,yE,y5],[yf,y1,y0,y3,y2,yE,y5],[y1,y4,y0,y3,ye,y2,yE,y5],[y8,y1,y4,y0,y3,y2,yE,y5],[y1,y4,y02,y0,y3,y2,yE,y5],[y1,y4,y02,y0,y3,y2,y5],[yQ,y1,y4,y0,y3,y2,yE,y5],[yQ,y1,y4,y0,y3,y2,y5],[y0R,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yE,yh],[yD,y1,y4,y0,y3,y2,yE],[y1,y4,y0,y0S,y3,y2,y5],[y1,y4,y0J,y0,y3,y2,y5],[y1,y4,y0,y3,y2c,y2,y5],[y1,y4,y0,y3,y2,yE,y5],[y0i,y1,y0,y6,y3,y2,y5],[y0i,yf,y1,y0,y3,y2,y5],[y0i,y1,y4,y0,y3,ye,y2,y5],[y0i,y8,y1,y4,y0,y3,y2,y5],[y0i,y1,y4,y0,y3,y2,yh],[y0i,yD,y1,y4,y0,y3,y2],[y1,y4,y0,y0h,y3,y2,y5],[y0A,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y3d,y2,y5],[y0a,y1,y4,y0,y3,y2,yl],[yf,y0a,y1,y0,y3,y2,y5],[y0a,y1,y4,y0,y3,ye,y2,y5],[y8,y0a,y1,y4,y0,y3,y2,y5],[y0a,y1,y4,y0,y3,y2,yh],[y1,y0,y6,y3,y2,yl],[y1,y4,y0,y3,ye,y2,yl],[y8,y1,y4,y0,y3,y2,yl],[y1,y4,yr,y0,y3,y2,yl],[y1,y4,y0,y3,y2,yb,yl],[yj,y1,y4,y0,y3,y2,yl],[ym,y1,y4,y0,y3,y2,yl],[y1,y4,y0,y3,y2,y9,yl],[yy,y1,y4,y0,y3,y2,yl],[yR,y1,y4,y0,y3,y2],[y1,y4,y0,y3,yJ,y2],[yn,y1,y0,y6,y3,y2],[yn,y1,y4,y0,y3,ye,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 5255 [0x66111e61661616e6,0xfac8b66161601960,0x416116ac8b8bc72d,0x1661162106260114,0x11e6d72df1144161,0x16116116116e72df,0x5b16116116191019,0xc99010b10b102e16,0xb04b22ec224b1b0e,0x65bac5572df883c1,0xacac2006ac622522,0xdb20ac0b1b0b3c02,0xac54c1df3c4bdb4b,0xac3c90096ac0505b,0xdac90eac0d0d02b0,8245560307788944,0xac1ed0ac14419119,0x4b3cec0e9ac0d061,0x672df4b3cec372df,0x72df4b2ec24b3cec,0x72df4b2ec2d3c4bf,0xb3c4b2ec24b3cecc,0xcdb723c4b1bec4c1,0x3cdb5c1df4bdb4b3,0xc4b99082df4bdb4b,0xbdb4bdb4bdb9ec93,0x90dad0d3c4bdb3c4,0xac2b182dfac92b2d,0xc9c0fac91d4b4b1d,0xdf4b4b282df1d1ea,0x2d4b9ac92d91d382,0xf001d4b4b1d2d4b9,0xdcb0ea00adcb0d10,0x10fadcb472df10fa,0x8b10f7cb0e0772df,0xbad10f00710f8bcb,0x2c0ad00b10f1b0,0xa0a03c0d0dad000d,0xd5d1e00d8b00d8b0,0xa1e0aa6c1df05d0a,0xbaad00ad0e05d05d,0x482df8b8b2bacbc,0xda0cbacba010f10f,0x235010f10f00d0a0,0x20332365bac56ac6,0xb02acac200388302,0xc500520ac0b1b0b2,91225455675558602,0xac0ac2b3000e3011,0xb0e2ac0aaac0d2b0,0x872df8804f1b08,0x462252265b452442,0xbac20ac0b1b0b406,0x505a00a7c1df04f8,0xe1010118bacac40,0x44582df442b4ac44,0x44682df4191649,0x561121506141ed04,0xf1810120a12115b1,0x111b1101e100972d,0x198b18b141500520,0x1df7b0df0110e091,74514773836824972,0x215ac12132e18b11,0x1312b12115b15611,0x133050520e130f6e,0x782df1ac0ac113b1,0x19411ac2bac10d10,0xebb2e12b01101191,0x9da72df889dbb220,0x5b856865b4524424,0x1df9d729d1e42646,0x505b45bb49dbb9c,0xc0408b182df9d464,0xe41919440e1412ba,0x46636645b5301101,0x882dfac4050055b5,0x1982df149110d044,0x33ed041614044694,0x242b32b2b36b226b,0xe3722b0e6b42244,0x418b48b2b2b4342b,0x15b156112154412b,0x72df181ac1214121,0x601520e1b0f6e1b,0x191194101ac05b51,0xb11ac1dfd1f01101,0x2b11482dfacac113,0xfb5bfb5b7225b2e1,0x7225b72c0f5bfb5b,0x2a82df7727725bfb,0xdfb82dfc0f6e2727,0x7227722772c0fc82,0xb1e2727d82df7227,0xb2b5b5b85b5b7225,0xfb5b02b5b5b085b5,0x25bfb7225b72fb5b,0x722082e82df87287,0x2727221bf82df087,0x80e2782282b82b9e,0x2df2b092df892b28,0x802026b748229819,0x2df722772020b80b,0x302b5b31e272729,0x2df7237272035b5b,0x492df3932231b039,0x3226b3470393bd3,0x5b37225b020b30b7,0xb7235bfb335b5b2b,0xdf7723725bfb7225,0x722e35e237233592,0x2df7323732373223,0x656565251e272369,0x5670df55b5fb55b5,0xb151565955b5055b,0x2792dfcb72cb725f,0x2501210525712175,0x2df10cf521121221,0x2df50cf5992df189,0x92df5bd1092df1a9,0x712522521121441b,0xc92df70cf1252175,0x501954125727175,0x710b51b0bd92df1,0x5bfb5b7225b1e12c,0xb72670df5bfb5bfb,0xdf7727725bfb7225,0xff92df6e27272e92,0x722a2df1a2df0a2d,0xa2df722772277227,0xdf798f7001e27273,0xe21e0721b7004a2,0xe072098f708b08b0,0x772e82df7728b771,0xdf792df77a2592df,0xb722e00da0e72e92,0x5d05d2c0700b21b0,0xd1e00e70e05d05d0,0x28b2b5a2df8b700a,0x27720c1fc1f0277,0x1022070c1f98fc1f,0x811ba11b82df8114,0x51c911892df11931,0xdf11215092df1121,0x5e0f0e11b2e16a2,0x5a2df8d8d1e1605,0xe123e10e5152b201,0x11251011017a2df0,0xf015251bd118a2df,77160452015036973,0x114101103e15598f,0x12b18ca11c82df9b,0xe11c911992df1193,0x1e162b101f0e18c2,0x5b51152b152b9b9b,0xb5d82df75b20b55b,0x2df5b5b51b0b5b25,0xb595692df5b5b529,0x95b55b5c92df0cf5,0xb51b0b5b1a56611c,0x656525aa2dfa5b10,0xb15615b54661e565,0x98fc1f72c1f5b655,0x15211ed122151152,0x1515ed11ed144151,0x2df9e04be01e1221,0x3b443b1e605fe0ba,0xe0da2df2e0ca2df0,0xb062e062e0601e61,0x6e020dfe060afe05,0xdf024421e601fe07,0x2662fa2df2e0ea2,0x703c03c05b062e0a,0x3ceb27204b04b020,0x700ba2df0022020,0x4b1b2df0b2df4b0e,0x3b2df2b2df2ebeb2,0x2df4b2df00f036f0,0x72e2724b04b4b05b,0xeb20722702270207,0x4b90912df094b24b,0x4b7b2df4b06b2df,0x1b02002203c7eb7,0xe070efe073e0201b,0x8b8b710f8b8b10fa,0x9b2df2e08b2df07,0x2e0a0710f8b10f1e,0x6ae08b1e08b008b,0xb0b2df660e161606,0xab2df668a6a20208,0xc69ab2df683630e6,0x244266bb2df61911,0xf61003001cb2df63,0x6a11a640660db2d,0x6008b272eb2df060,0x6bd6124426ab2df6,0xc2df6fb2df00100,0xdf660e1610e60660,0xab2df69ba6a8b1b2,0x6619191c2df36366,0xdf5e0ab4e0a11a64,0x64e02b2df1e072c2,0x55f03c2df25b421e,0x33c2df3e0441e0,0x5b2b005b36e04066,0xab0603002b00300,0xea2df00ca2df0e04,0x2df0074c2df2ab00,0xf03b2dfab0231b5c,0xab0ab030ab038b2d,0x93bd36c2df3934e0,0x30b6002ab5b34423,0x360ab43442e3000b,0xf037c2df60ab3430,0xb421e68e06608c2d,0x7b4e080f03c2df25,0x2df442e04b2df3e0,0x82e040660063e03c,0xb27b005bd1f1e05b,0xc2df9c2df962e027,0xb84427b96db2df8a,0xf3e00b60b60027b5,0x407b060600800d1,0xb0fa2df00da2df0e,0xb07b9b2df05b2df7,0xdf861e07b07b0607,0x6607b0e487b61c2,0xdf06bc2df607b646,0x961e0610660cc2,0xb2df166bd1002126,0x915b161210e066d,0x606063e00b10b10,0xc060060e06010010,4515456696921594,0x1bb2df161e010406,0x1614110110144166,0x1106061dc2df6610,0x66466060606062e0,0x2df70e06000e6060,0x3b040606078b07b,0xb2e6060700b0600b,0x660607c2df63b443,0x90601c696e6bc2df,0xe65b60e0dc2df0e6,0xe06de0a00b60b0a3,0x1e601fe076e0208f,0x2df2e08c2df02442,0xd06090e0902662cc,0x3b5b5b3b5b3b5b04,0x23b03b5b3b3b5b5b,0xbfb4e3b5b3b5b03b,0x2df8ec2df88fb3b3,0xb842803b23b088fc,0x5b83b3b83b483b88,0x83b0e483b82b840e,0x2b0d2df3b9483b3b,0x3b03b23b93b1d2df,0xb0b3b0b3b03b23b4,0x2d2df3b83b443b03,0x3b5b1e3b3d2df83b,0x3035b3b03b233b5b,0xb35b3b335b5b3b5b,0x27c03fb3b3bfb3e3,0x1b5d2df08b74d2df,0xd2df8b6d2df7c323,0x3b7c7c3b38b7c337,0x3935b5b37c3b3b7c,0x343b2393bd38d2df,0x3b0b30b3b0323b0,0x37c33b33b43442e3,0xf7c39d2df3b33b34,0x656565251e3bad2d,0x525055b555b555b5,0xf2cbfb2541515659,0x105511528bcbbd2d,0x1452112122125012,0x10d2df1455cd2df1,0xb5b52112144145bd,0x1954154151454155,0xb51b0b410521450,0x7ce02be01e12c041,0x80f024421e605fe0,0x9026621e055f2e0,0xae05b1e06006090e,0xbec2df2b3cdb22db,0xb227db6d2df2b3cd,0xdbbd2dfeb9db772d,0xceb2db73ceb9eb3c,0xbdb72721bdb4c1b3,0xb3cdb7db2db2bdb2,0xbdb2723ceb2dbebd,0x2dfeb78b772db3ce,0xbeb22ebeb2eb2bdd,0xb2272273e272eb2e,0x72ebed2dfeb22ebe,0x7008b5d8bdd001e2,0xb5dfc2df8b8b5d0e,0xd8b8ba5d7d2df8b8,0xb0b8bdd2e0a8b8b5,0xe71e02c08b00b5d1,0x8b708b8b08b08b00,0x705d05d05d05d1e0,0xe8bad00ad0071e07,0x2bbb0df078b8b71,0x708b00e8b078b8b7,0x91193883a88a1107,0x5b150d2df13b5b35,0x11b14a66fd2df33b,0x1f416610505e0fa4,0x2b5420208bdd2df1,0x4720e2df442b40e5,0xf2b3b5b15066021e,0xa11bd13b5b451e2d,0x2df149342b3a9b9b,0x418c14a661c941cd,0x8b2722b0500501fa,0x660244242b558b0,0xb58b2b2b4166142b,0x73b0b55b5b544542,0xd2df3b5b50b3b5b5,0x545959d2df3b5b52,0x1b0b5b6a50e6955b,0x5652e2dfa5b3b0b5,0x6541e65b2e565656,0x8bed2df78b5b655b,0x6ed3b443b544578b,0x6ed3b443b5445ed6,0x663b44d63b545ed6,0x653e2df64d6003b,0x2522002252c04d,0xf4d4d53d2df4d4d5,0x2e0954d54595ad2d,0x5b466063e04d04d,0x50505051e062062,0x2028b072021e025,0x5452442544520205,0x5b9d008009d1e02,0xe07020606005b80,0xdf0772207004e2df,0x2022002200225e2,0xf6e2df864e020202,0x22782268e2df7e2d,0xdf9e2df896006600,0xb7482296be2dfae2,0x672000b60b600226,0x30220706ce2df602,0x37272005b2b1e05b,0x3930e01b0de2df02,0xb3472393bd3ee2df,0x31b0bfe2df600226,0x2b0031e02c0700b,0xf2df0e070206030,0x231f2df077220700,0x2df331e020203020,0x22372333f2df32f,0x4f2df60237300360,0x606062e0220703,0xe060100610096001,0x25f2df072060060,72622880488161793,0xd19e2df10e61161e,0x1211e0110144166b,0x191412160161020e,0xe0110e00b10b1002,0xe00f2df0e04e2dfc,0xfbae05b0060e060,0x16ce072e047e062e,0x62e01e11e0144161,0x5e2df02fe0202fe0,0x5f2df0e01f2df0e0,0x3e0704fe0700a0e0,0x10f7f2df6f2df10f,0xf00210f721e02772,0x811a181614e0cb0d,0x1192f2df3116e2df,0x110109e2df110109,0x161101063e18f2df,0xe1620106f2df8d61,0xdf1100101106e160,0x10e011001bd119f2,0x3e16100112210fb6,0x2df11a19b1610110,0x93f2df3118e2df7e,0xf9b61161164e1911,0xb06600e16117f2d,0xce2df6600b06070,0x1916061904f2df66,0x1e0a10b00b1a05b6,0x640e606101060606,0x2cb0df0720e0100,0x1611620101020201,0x1e10e01e16116144,0x773cbc1df3c26f3c,0xcd3c6f1dfcdaf2df,0xd0e1b1e73cba2df7,0xdf7cdcf2dfbf2dfc,0xc1b1b4c7ef2dfdf2,0x4c1e7cdff2df7cd4,0xdfcd74c1b1b003df,0x4c1b4c1bcd7cd103,0xb61b4c1b1b7203df,0x1f6116611f611f61,0xf61461065b1015b1,0x60e1bbf2df0e1b70,0x11b1b011b101b611,0x641f61b111b11b1b,0x11b14412e6303df1,0x1b3e1303df8c11b1,0x1b17141417141f11,73846697321627905,0xdf7403dfcb015b2b,0x10e61b08ccb71503,0x1714141711b303df,0xb68c6cb8c101018c,0x1f617f1df1662b62,0xf8ccb8c70f614614,0x4161168c8ccbcf2d,0x303df166cb11cb14,0x18c118c1441641f6,0xb2271e141f118c3e,0xb2b015b3b03b5b13,0x13b3b13b1143b2b3,0x702603df772010e2,0x2114230f7727711b,0x616b442117712721,0x1717716171703df1,0x3df4411430f1010,0x3e130f112b710e48,0x45f1e1903df1130f,0xc1df9d0af9d45f77,0x45b404fb45b6e4c,0x2df745f474a03df4,0x406e47780df45fdf,0x3e4803df6e47400e,0xe46b6e460e46be47,0x5b404045b0e40405,0xe6bb03df6b46b06b,0xe462e4647441b01,0xf6b46b06b1b01e6b,0xb5e41e2b1e6bc03d,0x4ee6bef2df0e6b76,0xb1e43e6b4d03df6e,73101791292244710,0x10e4027172015b3b,0x717716171e03df16,0xd1f3b227b0f10101,0xb3b13b1143bd1f3b,0x1142b0f77270e213,0x4714114211712212,0xb0f11b0f4d03df0e,0x1b0f11711f03df11,0xdc676cb1e1013df1,0x61461af1df166dc6,0x4065b101fb45b414,0x103df7cb476113df,0xe4161167db0dfcb,0x1474014104db0df1,0xf03df10e41611641,0x313df44141213df4,0x1144141614614114,0x1010142e16614114,0x42015b3b01065b14,0x1441447144710271,0xf622cb4101014166,0x13b61611665cf65c,0x62eb0dfcb72cb0e2,0x1162114712421211,0x141614114710e416,0x41f661e141141146,0x6413df64c61b62c6,0xb64641b1b66513df,0x1df0e64d64d64d61,0xb64d64d770df66bf,0xf64c4c1b203df4c1,0x41f64c1b41b61b41,89496162052039711,0xa65b65ba5b6a4646,0x61b6a70fa6cf1df6,0x13df7a65b65b70fa,0x72ea7aa7aa790fa6,0xfa70f713df70fa7a,0xf7a913df813dfa70,0xa2c2ca7b13dfa13d,0xe7ac13dfa77a70f7,0x270e2727727724c0,0x3c1e2d0f72613df7,0x7227dc1df3c721df,0x772d0f3cdf1dfd0f,0x3dfd13dfd0f0e2c2,0xe272d0f2772d0fe1,0xa82ea1b1b62d0f73,0xfa713df70fe0faa8,0xf80ae0f80a70fa70,0x611fa86a8da8dae0,0x5b8065b11fa66a68,0xd13df8a611f68d06,0xa280a2802ea8e0fa,0xf13df21fa70fa8a8,0xf21f8023df88d2ea,0x8d8da21faf13df70,0x8223df21f123df82,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[y8,yn,y1,y4,y0,y3,y2],[yn,y1,y4,y0,y3,y2,yb],[yj,yn,y1,y4,y0,y3,y2],[yn,y1,y4,y0,y3,y2,y9],[yA,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y6,y3,ye,y2,y5],[y8,y1,y4,y0,y6,y3,y2,y5],[yx,y1,y4,y0,y3,y2,y5],[yZ,y1,y0,y6,y3,y2,y5],[yA,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,ye,y2,y5],[y8,y1,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y2,yb,y5],[yj,y1,y0,y6,y3,y2,y5],[yx,y1,y0,y6,y3,y2,y5],[y1,y0,yI,y6,y3,y2],[yN,y1,y0,y6,y3,y2],[y1,y0,y6,y3,y2,y9,y5],[y1,y0,y6,y3,y2,yh],[yD,y1,y0,y6,y3,y2],[y1,y0,y6,y3,y2,y5],[yf,y1,y0,y3,ye,y2,y5],[y8,yf,y1,y0,y3,y2,y5],[yf,y1,yr,y0,y3,y2,y5],[yf,y1,y0,y3,y2,yb,y5],[yj,yf,y1,y0,y3,y2,y5],[yf,ym,y1,y0,y3,y2,y5],[yf,y1,y0,y3,y2,y9,y5],[yy,yf,y1,y0,y3,y2,y5],[y1,y2j,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y5z,y2,y5],[yL,y1,y4,y0,y3,ye,y2,y5],[y8,yL,y1,y4,y0,y3,y2,y5],[y34,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,ye,y2,yo,y5],[y8,y1,y4,y0,y3,y2,yo,y5],[yj,y1,y4,y0,y3,yo,y5],[y1,y4,y37,y0,y3,y2,y5],[yS,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,yo,y9,y5],[y0l,y1,y4,y0,y3,y2,y5],[y1,y5A,y4,y0,y3,y2,y5],[y1,y4,y0,y29,y3,y2,y5],[y1,y5B,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y0H,y2,y5],[yB,y1,y4,y0,y3,ye,y2,y5],[y8,yB,y1,y4,y0,y3,y2,y5],[yj,yB,y1,y4,y0,y3,y5],[yB,y1,y4,y0,y3,y9,y5],[y1c,y1,y4,y0,y3,ye,y2,y5],[y1,y4,y0,y3,ye,y0x,y2,y5],[y5C,y1,y4,y0,y3,ye,y2,y5],[y0p,y1,y4,y0,y3,ye,y2,y5],[y0p,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,ye,y2e,y2,y5],[y1L,y1,y4,y0,y3,ye,y2,y5],[y8,y1,y4,y0,ye,y2,y5],[y1,y4,yr,y0,y3,ye,y2,y5],[y1,y4,y0,y3,ye,y2,yb,y5],[yj,y1,y4,y0,y3,ye,y2,y5],[ym,y1,y4,y0,y3,ye,y2,y5],[y1,y4,y0,y3,y2d,ye,y2,y5],[y1,y4,y0,y3,ye,y2,y06,y5],[y1,y4,y0,y3,y2,y06,y5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 5293 [0xb0a01f2b01f21f0a,0x6423df0323df65b2,0x9b0afb5b523df2b0,0xc001fa29b72623df,0xb70ff13df21f0ea2,0x23df2b723df21f29,0xa01f2ea8c8c629b8,0xa9baa70fa70faa2b,0xf6a62b62ba9b6a9b,0xa62b69b70fa6ef1d,0x2ea9b01fae13df9b,0xaf13df21faa9ba9b,0xa9b2b923df9ba70f,0x28282e20e49ba21f,0x2722722472a13df7,0xf889d72277802780,0x44249d102df4ec1d,0xa23df5b8085b9d2,0x2e272425a0df8728,0x8923df8422082208,0x3df43e2b23df4272,0x4a8123df8a4724c2,0xf702b23df74d23df,0xc07274f23df7e23d,0x6b5b2b0402b5b42,0x2c06a0df6b227272,0x23df4033df4a40e2,0xe20e6b7b23df4a48,0xe2472b13df727272,0x2df41e2b6b226b1,0xdf6b726b244242b2,0x72270e26b26b26a0,0x23df42242b023df4,0xa72ea4462442272b,0x40a2a2aa7a70faa7,0xa6dc6dca22a770a7,0xc246270fa6302df6,0xdfa72a065b4065bd,0x220a72a722ea20c0,0xdf42a21f21fa220a,0x233df133df724c23,0x33df823df4123df4,0xea2e2aa2aa433df3,0x5b0e01b5e075e00,0x20e040e090e0609,0xecfbe01b2e02c0e,0xe076e079e020062e,0x26621e027721e64,0xf884f1b881b4e060,0xa3a81b0803c68611,0x1b3091b890e31b1b,0x1b81b2321b1b0282,0xc980e9898aa1e1b8,0x21b31b9533df1811,0xfa814810e901021,0x8281b89ba1b11b1e,0x33c003c00b0b028d,0x91b08c223229b1b0,0xb029b9b21b80ea9,0x8f73f8c9b9b8c00b,0x8c0d502df69b62bb,0xc9b90e38c8ca3a9b,0x91199889aa5e9b98,0x19b101fa9b19b9b1,0xd0103d5b19b8ca8c,0xc10e9217272015b3,0x412122199011b3d8,0xb8c10b12c0712141,0xf1afe6fa22a011b0,0x91702df19fbf581d,0x72a7a18c1a17710d,0xa7219291219928ca,0xd91533df19a11a17,0x9219129a11a17710,0xcdb22db1e17198c1,0xc700f2b1bdb4c2b3,0x3cdb633df3c9db73,0x2db227db772db93c,0x72721bdb4c1b3c6c,0x2722b3cdb2af2bdb,0xb902df3cdb3c72db,0xcdb22db72db3c3cd,0x3df2b0e6c72db3c6,0x6c22772a80df2b73,0x72272273e272726c,0xe2726c833df6c227,0x4c933df00f02201,0xdf4b9073c73c3c1b,0x772094b512df0a33,0x33df01b072702270,0xf3c3af03c204c1bb,0xdf04b272203c703b,0x70220082df4ba02,0x4b0e0700af2df002,0x27724bd33dfc33df,0x7270e2724b04b4b0,0xf4b024b720722702,0x7f30220704be33d,0x3df88733df34bf88,0x815f83c392d2d9c3,0xf0b2df8df33df33c,0x1bbf2df1b88ddd2d,0xf392d90e1bd13df8,0x831b383832e9043d,0x2d39143dfc0f82d9,0xf888d88d991b1b28,0xd38343df1b1b243d,0xd1b98d92d9043df2,0xdf3443df8232d892,0x281b31b1b2328543,0x643df2b3c381b1b8,0x31e0d0e93c2b00f3,0xdf743df232d043df,0x8c2329b943df3843,0x2b2b94f329b1b31b,0x9d33df9b9b2b3c8f,0xdf9b2d92bb02df2d,0xcf2df8c9b9b2b1b2,0x3990e8ce13df9b8c,0x3a43df392d9043df,0xb9c0f9b99b38c39b,0x43df9b9bb43df2e9,0xb92d8c99b92d99bc,0xf886cf17f1e9b2d9,0xfeb72271d1df981d,0xebeb2eb182df012d,0xf3c836f83cd43df2,0xf2dfeb2f43dfe43d,0x43df8eb78b872ebd,0x83e2053dfeb2728a,0x278272272272eb28,0xfeb2272270e21b82,0x43df89eb72eb153d,0x3dfeb2253dfeb984,0xe2053df7eb72eb35,0xdf2b3c3221b81b83,0xf72233c2b00f3453,0x3df3931c0df7553d,0x53dfeb93943df365,0x34c1b753df6b2370,0xdf2b2b49f372721b,0x2b112df372273a81,0xbef2df6b22ebeb23,0x3dfeb22e30e6b726,0x223723236b327205,0x323eb32722727227,0xc0f1e2723853df6b,0xd512dfc0fc0f3d3c,0xb8cc0f3d2dc0f3c3,0x70e20e73d2e22e91,0x24c1bc0f3d1b3d72,0xd1dfb81df4af7cf2,0xf212dfc0f972272,0xff2df722772c0f9c,0x143dfc0f978c7727,0x927722772c0f9c0f,0x2272272722929229,0x29c0f3d922972927,0x81df231df59f1e27,0x727953df723d1dfc,0x82df612df22f7227,0x2b30df72277222f2,0x43df243df22f0e2c,0x3df72772277222fb,0x270e27271e2772a5,0xb24c1b721b277227,0x4c1b721b77221b21,0xdfd81df9cf69f2e2,0x12dff70df72274d1,0xb2772f70df382df7,0x3df343dff70df0e1,0xe27272772f70dfc4,0x1df5bf5af79f2773,0x2d812df2d972275d,0x3cb53df2ebeb22d9,0xc53df3ceb912dfeb,0x2eb103dfeb2d53df,0xdfeb292d2d978b77,0x53dfe53df72eb153,0xf943dfeb443dfebf,0x92ebeb2163df063d,0x7eb220e722722972,0x2e299299272270e2,0xeb3e20e97292deb9,0xbf46f89f221beb1b,0x3df77833df6d1df6,0xdf7b2df792d2d9e3,0xdf4c1b4c1b4c7ed2,0xdf792d2d90e1b263,0xc1b1b4c7853df353,0x63df4c1e79c0f794,0xb2e792d974c1b1b3,0x2772463df724c1b1,0x1e22d0e70e272727,0x7d1df7bf6afef0df,0x2c277292d2d97227,0x9729277292d2d90e,0xf3c76f3c29791e2,0x2277293c2d972270,0xd2d90e1b721b4c1b,0x972921b1b2277292,0xd1b92979272272e2,0xd0e1ba1ba1e27292,0xa1b1b031b3a1ba32,0xea1b1ba1b1ba1b30,0x8ad33cbcb338831,0xdf8b8b5a2df03ad8,0xa0d3e0fa0e1ba6f2,0x38383aa3a3563df3,0x3cb3563df8c3a31b,0x38b8730da31ba3cb,0xa0a0b30b1b03788b,0xad32d8c2dcba1b1b,0x3df3aa3ad2b0302b,0x3df8b38b8b731b56,0xca0a0b30bcb03766,0xc8ba3aa32d0e8ca8,0x332b2b31ea8c8ba8,0x8b2b0d3cbe12dfcb,0xfacb8ccba7f2df8b,0xb3a0d3563df3a301,0x3cb3a3cb3763df38,0xacbcba0da38ca3cb,0xdf730f72b8b30f8b,0xf7238b8b30e21c0,0x3ad7077327727273,0x32b122df332b2b30,0x6b7372730f722772,0x3772a373863df3a3,0x3df71e3020b30b20,0x3237323737273796,0xbb8bbb1e272330f7,0x7bb8b8b2ebb7788b,0x8bb8b80bb780bb8b,0xbbb8d1df88d5f8bb,0x8ad8b78b8b7bb8b8,0x780df45f808b8b80,0xbb8b8bb5a0df845f,0x778788b8b7963df7,0xbb8b7bb8b8bbb1e8,0xb8bbb8b8babb8b8a,0x87788b6b8b8b8bb8,0x76b76b080b80b808,0x3773ad8b0308b8b3,0xb030e8ba38b38b3a,0xc08b6b0b31b0b6b6,0x7e6b36b6b373e6b2,0xb8b738b8b332b2b3,0xb72e36a0df2e6b78,0x6b36b37a63df78b8,0xb8b6b36b6b3738b3,0xf87208b0f8021e6,0x728b88b80e2b0f8b,0x207722882728b0f,0x2b63df7a28b78ad7,0x20b20b202772a77,0x22df8b9d1df88e5f,0xf7227728b482df2,0x8728763df88b727b,0xdf7228827a63df77,0xe2727b0f72727c63,0xb8b2ea0e78ba8ba1,0xbcb0a8bcb0a8b7a8,0xf191df56ff5f1ea8,0xbacb322dfcbaad1d,0xcb0cbad8b78b8b78,0xacbdb0dfcba08b8b,0xe8b7acbcba0c0df,0xbcbd63df8bc63df7,0xbcbae63df8b8bcb8,0xaa77cb7cbaa70eac,0xaacbcb1ea8baa8b,0x8bcb0a0a0bcb0bcb,0x7728b70207720a72,0x1ea8b7cb8b7728b,0xe28ba8ba0a0b20b2,0xb4f1ea72a8b72ea0,0xcbabd1df291df08f,0xbeb0dfcba2772acb,0x7278b72acbcba7ac,0xaa7aa7cb0eacbcba,0x80f7e0a22a7aa8b,0x90e05b0e01b09fe,0x79e040e0209060e,0x26621e027721e6ce,0x9b0df3a22a4e0600,0x1015b3311339b0df,0x37a11b1a1771035b,0x219323121331ba72,0x10d3a11a1a212301,0x7193011b11b33bd1,0x111b3e1221a11313,0xb10b101214141217,0xd1b311f3631e1010,0x131341a339119332,0x3a3381b080383a1,0x231030b02389e302,0x2b0039390011b33,0x239b2e31b033223,0x332d9b32b363030b,0x3139b11c931bd139,0xa339b8c32b2b3a11,0xf0e0f63dfbe04e3,0xe01b0e090e060908,0xf6e01b2e02c0e020,0xe076e045e062e0c4,0x26621e024421e6c,0x1f08004f1b84e060,0x2120111b881b6861,0x81b1b0e1a1a21b10,0x4489b8383880ea8a,0x32448822881b1919,0xdf81223221073df8,0xe0fa8aa00b0b0173,0x4f0004fa1b11b1,0xb1b8aa1b08b0e29b,0xbbd9b1249b49b229,0x3df9b273df221229,0x22df8b9b00b0b037,0x18b9b9b469b62b45,0xba88a9b9b0e1a1a1,0xb99b4473df39b349,0x9b4573df9b1911c9,0x4a8c19b101fa9baa,0xe206b6b24206b1e,0xb1b6b6b24206b3e4,0xb6b2726b420e6b21,0x222e4dd1df8827f6,0x6b6b726b720e6b24,0xb246b226b6b426b2,0x82424884846b0e26,0x422426b6b24673df,0x2726b2242420e6b2,0x3883035b8085b372,0xf42244232b722df3,0x30f0877220372430,0x232330f87223231b,0x773df3932235e237,0x322031b82393bd3,0x243482e3020b30b8,0x72330f4323432383,0xdf080873df5b81e2,0x70e21b0b0f85b973,0x3dfa73df980e2082,0xb0f42294173df8b7,0xb80b802272081b1b,0x8837fb0f72727020,0x24582df822df4e8f,0x77228724b0f42244,0x722b0f772422b0f8,0x73df8470e27270e2,0x8224673df4487284,0xf42724c73df4228,0x4f8ba272a1e2724b,0xdf4afd1df8bfbcfd,0xe4a2e42244a4922,0x2a4a4aa28ba72a7a,0x40ea4a420a240a47,0xf4c73df42424a44a,0xa249aa44a1e4d73d,0x1b44aa4aa0e243d9,0x4aa4224a9a0a21b4,97738891487195556,0x3df143dbd19a2122,0x1011b12122143d17,0x11b0b410b12c0419,0x591dfccf99fa22a0,0x1a682df114a0e1df,0x28ba72a7a141a144,0x4aa11a1a212a121a,0xa11a1441a573df11,0x1e141140e141411,0xe080f01fe0200fe,0x9060e090e0e73df,0xe076e079e05b0e02,0x26621e027721e64,0x8847fbb22bb4e060,0x8b5b8085b8b1e1df,0xf722772bb8b8bbb0,0xbbb7722bb727780d,0x1b8b0bb7220bb228,0x5e27270e2bb2bb22,0xe28b78272bb8b8bb,0x29bb0e8b89bb2880,0x802026b8b7481b27,0x272bb8b72020b80b,0x8085b31e272bb8b7,0xb338836b226b035b,0x3720e6b2277238b8,0x231b06b6b2372720,0x34803938b38b3932,0x3020b30b6b03226b,0xe236b23236b6b722,0x73236b3223822e35,0x22a1e27236b6b323,0xe1df691df8afa9fa,0x5b3d8ba1b22df1a2,0xdf1a144103d5b101,0x21a28ba72a7a1db0,0x4a4212201219a2a1,0xb1c0f3da11aa11a1,0x11a1441c0f3d8b18,0x118b1120e121221a,0xb10b101019141217,0x1811b18b162e1010,0x12118b1121191193,0x810107b0df3e18b1,0xa0e181a1120101b8,0x11018b0e125e1811,0x12118b118b112110,0x1b01122107b0df00,76588341635703201,0x119318b19b18b161,0xa118b9b9b18b4e19,0x478b71e18b1180e1,0x6b6b27206b8b48b,0x6b248b48b440e21b,0x8b826b427272720e,0xb226b1e242726b72,0x248b8b41cf88e4f6,0xb26b6b726b720e6b,0xb6b288b842e26b26,0x4427171720e6b226,0xaa190e1917718b71,0x9bf18f16fa22a1e1,0x8ba1d22df1a4e1df,0x7a1db0df1a8b118b,76748186383525674,0xf73df8ba11aa11a2,0xb11221a11a8b8b11,0x93933a3833e17118,0x11b1331341033911,0x83df161133e0fa3,0xdf0e311f11f35b15,0xf2e30e53533fd183,0x3ed363383df3283d,0x61130101083df163,0x160e16811a801088,0xe19af1103f111c18,0x83df1101101e15b1,0x18133e1583df0e14,0xe1011461df11661a,0x15b1533e0f0e11b4,0x91988111e8166f16,0x1193933a383be10e,0x133a11313415b339,0xf0336666f1601031,0xe3783df6e30683d,0x1cce03603b3883df,0xe090e060905b090,0x62e066fde020e04,0xdf3363ce0f33dfae,0x1e03b3983df33783,0x1183df4e06006363,0xb88161111f683df1,0x80e1321211b1a991,0x533df1e1a1a0e919,0x11b0e1e0fbe101e1,0x39119393311cb363,0x1b3883a113134103,0x8e31b1a212311338,0x812b12b1a31b3238,0xb8c11c1c3bdcb1bd,0x3883cb88cb5e11b1,0x2df1783df3103f13,0xdf81303df1812bab,0x563df8043df83f13,0xc381181cb8131133,0xf6ae1811313811c1,0x3df1818d13113111,0x1183110e311b1aa8,0x30e133e141191193,0x3df889d857fce131,0xb2bb0e8468611f98,0x130ebb8bb88a8a2b,0x81911c8944840e13,0x32443872384b83df,0x2880e219bb948178,0xf83311f363a11a33,0x39119111ba33c83d,0xfa311b1338371f3,0xf432b151df3abf3e,0x3e38836b20e3023d,0x1236b32342e31331,0xdf11981a18111f16,0x114119911c911d83,0x13b11d1f3e11c112,0x130e180e182111e8,0xf63e1e83df0e126e,0x8d10e2df13113111,0x311b1af83df18133,0x13139331e1318311,0x1093df5e146e1919,0x3df11283df1e120e,0x11bb0e8161111f88,0xf181bb0e18811a8,0x93df1e1b83df1e16,0xb88bb7e120e14110,0x1bb11bb2cf8867fb,0x418045b1015b4144,0xb443df8bb123df81,0xb1bb81bb11bb88bb,0x1bb811bb2801210b,0x8118460f81481bb1,0xe1441411411442e1,4480610562]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[y00,y1,y4,y0,y3,ye,y2,y5],[y00,y1,y4,y0,y3,y2,y5],[y2f,y1,y4,y0,y3,ye,y2,y5],[y8,y1,yX,y4,y0,y3,y2,y5],[y1,yX,y4,y0,y3,y2,y5],[y8,yV,y1,y4,y0,y3,y2,y5],[y8,y1,y4,yw,y0,y3,y2,y5],[y8,y1,yw,y0,y3,y2,y5],[y1,yw,y0,y3,y2,y5],[y8,y1,y16,y0,y3,y2,y5],[y8,y1,y4,y0,y3,y2,yK,y5],[y1,y4,y0,y3,y2,yK,y5],[y1y,y1,y4,y0,y3,y2,y5],[y8,y1,y4,y0,y3,y0W,y2,y5],[y8,y1,y4,yr,y0,y3,y2,y5],[y8,y1,y4,y0,y3,y2,yb,y5],[yj,y8,y1,y4,y0,y3,y2,y5],[y8,ym,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y5D,y3,y2,y5],[y1,y0,yP,y3,y2,y5],[yj,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,yM,y2,y5],[y1,y4,yr,y0,y3,yb,y5],[y1,y4,yr,y0,y3,y2,yh],[y3e,y1,y4,y0,y3,y2,yb,y5],[y0o,y1,y4,y0,y3,y2,yb,y5],[y0o,y1,y4,y0,y3,y2,y5],[yj,y1,y4,y0,y3,yb,y5],[y1,y4,y0,y3,yb,y9,y5],[yy,y1,y4,y0,y3,yb,y5],[yq,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yb,yh],[yD,y1,y4,y0,y3,y2,yb],[yj,y1,y1B,y4,y0,y3,y2,y5],[y1,y1B,y4,y0,y3,y2,y5],[yj,y0T,y1,y4,y0,y3,y2,y5],[yj,y1,yC,y0,y3,y2,y5],[y1,yC,y0,y3,y2,y5],[yj,y1,y24,y0,y3,y2,y5],[y1,y4,y0,y3,y0b,y2,y5],[y1,y4,y0,y3,y2,yb,y5],[yj,y1,y4,y0,y3,y2,y1b],[yj,y1,y4,y0,y3,y2,y26],[yj,ym,y1,y4,y0,y3,y5],[yj,y1,y4,y0,y3,y2,yh],[yj,yD,y1,y4,y0,y3,y2],[y1,y5E,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y01,y2,y5],[ym,y1,y4,y0,y3,y9,y5],[ym,y1,y4,y0,y3,y2,yh],[y0m,y1,y4,y0,y3,y2,y9,y5],[yO,y1,y4,y0,y3,y2,y9,y5],[yO,y1,y4,y0,y3,y2,y5],[y1,y4,yp,y0,y3,y2,y9,y5],[y1,y4,yp,y0,y3,y2,y5],[yG,y1,y4,y0,y3,y2,y9,y5],[yG,y1,y4,y0,y3,y2,y5],[y1,y5F,y4,y0,y3,y2,y5],[y1,y4,y0,y1h,y3,y2,y5],[y1,y4,y5G,y0,y3,y2,y5],[yk,y1,y4,y0,y3,y2],[y1,y08,y4,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 789) (nx := stop_x_7) (decHints stop_P 5039 [0x9119191313131313,0x13e0f0e11b2e1211,0x183110e321f14131,0x3df1147e13130e13,0x35b103015b31e119,0x1931c16b30123210,0x4101441914141912,0x8d8b2c0410b11b0b,0x31133bbf28f38b8d,0xf4141410e47a2df1,0x8b8b543df8d3223d,0x41148b10e4131133,0x13e83df134413113,0xe141141141141141,0xf11481a18111f162,0x1383df3e1411d83d,0x180e182111e813b1,0xf62e1193df0e124e,0x2b05b62b6001990d,0x2b2b393df293df,0x3b2b493df3b62b66,0x1e22df1633110660,0xa9b6a323df1e6116,0x1c96103f16992b63,0x62b62b2ba11a1461,0xdf0065e080f5e01e,0x1c6e0423df9e09a2,0x9060e090905b0e0,0xce0643df9e040e02,0xe03b2b593df3b1e6,0xb510664e06001e61,0xf693df2bddbd6165,0x9893dfdd2b2b793d,0xf2b993df2b11f2b9,0xb9ba11ed66eda93d,0xb1a8f12b932b69a9,0xb18c12ba14411c92,0x1f22df12b3301fa2,0x523df21f0e2b112b,0xcb1c1c92b2b92b2b,0x8ca1693dfcb293df,0x288990aa8cacb221,0xb9bcba9b9ba29b9b,0xbcb0dcb69b6cbcb9,0x9b191193cb9b3119,0x199a9b39b119b19b,0xb101fa9b19b9b191,0xbd19bcb9889a8c19,0x93df2bbd1393df2b,0xdbd10e91b8c8ccb7,0x2121bd1b93df1212,0xcb9b9bcb218c18c1,0xd91032df1932b2b3,0x3df19b12beb2df12,0xb2d9b3623df9b140,0x9b19b9b1911998cc,0x999bd93df11c93df,0x313e93df192d9bd1,0x2d192d1919199b11,0x1df38fb9f72271e1,0x77292d2d96e1dfa9,0xb7727727503df722,0xd9272272e2972991,0x29792772277292d2,0x2bbd11e27292d79,0x78c2dcb893df2b01,0xb18b1bd11bbd1aa3,0x10b10b101f93df18,0xf1332b2b3a8c8ca0,0x1a18b8b10d31132d,0x38ca2d8c301fa18c,0x11a8c1a8c8b13113,0x3138b1a0d3bd1a3a,0xf2e10d118c3e1a11,0xdf9b11993df1493d,0xd1e1bb18bbb11b93,0x146142e120e1411b,0x1a9b18b743df21f1,0x19190e194131140e,0x48f77fbb9b9bbb6e,0x2df1bb7e1dfb91df,0x4045b114414bb123,0x723df9b1419b015b,0xb9b8bbb843df9bbb,0x29b0119b9b19b11b,0xb11bb9b119b210bb,0x441c110e40a3df1b,0x114119b119b219bb,0x1411411419141914,0xb1010b10b102e144,0x1fb5b440180f0445,0xf431b044217249b0,0x1b0b410144144171,0xcb9b9bcb2c0410b1,0x431332df1332b2b3,0x823df9b1419b1441,0x11338bcb943df9b3,0x9b119b8b19b49b13,0xb11393f134413113,0xdf13b2e141143e19,0xf93df9b112211a93,0xe1bd0e121141e141,0xdf9b9b112b6160f2,0x49160f0e1a9b1663,0x12b13b9e19193113,0xc1121130f9b11221,0xa3df2e1319194111,0xb13112b62e120e10,0x318c1a1a3df19b19,0x1c911bd1193119b3,0x593df9d2e13135e1,0xb272e93dfbb9da1f,0x3472388bbbb8bbb8,0x7f244260f460f244,0x462b4832dfc91df8,0xba8ba43df923df46,0xe1313bb88bb9ba9,0x13a11a3344191944,0x32b3632139937334,0x9118ca332a3df9b3,0x8c133431c931bd13,0x72332b32b301fa31,0x37233443e36b6b33,0x4332b432b2b3236b,0xb14113313311e38b,0xb0f9b112211d1f13,0x63e193f0e121e141,0xe1911941a19b12b1,0x11763df9b9b160f4,0xe080f2e02e130e18,0xe080f06fe079e029,0xe092e027721e65b2,0x627e05b0e0209060,0xdfaafc9f4e060026,0x80df72278e1dfd91,0x180df782df152df1,0x27727603df722772,0xfa83df180df1b727,0x7722772180df1a3d,0x2772272273e27272,0x5b31e27273a3df72,0xb237242035b40304,0x34343932231b06b6,0xb31b0b6b6b030e49,0xb2b36b226b2c0420,0x20e6b22442344332,0x2236b2336b6b7237,0x24422e31e26b226b,0x6b6b32343236b327,0x68f3cb22cb1e2423,0xf31252df133e91df,0x1441035b1015b371,0xfcb723721703df12,0x301210331133863d,0x171f321127127212,0x193411b171f33bd1,0x22121137134a3df4,0xa3df771f1120e121,0x1012191412171715,0x7372271e1010b10b,0xb32b452df3388337,0x4803df426a3df882,0x63df872337272372,0x4433e28228372339,0xa3df773734a3df33,0xe21e323238a3df7,0x39a3df4343832383,0x3b5b13b227288272,0x3f91df3b3615b3b6,0x30f13b13b3b13113,0xdf7720b1aa3df3b1,0xf7723711b70b23a3,0x1177127213113330,0xa3df71f71916b432,0xb1a17711c971715,0x49a3df43113a10b1,0x1222e130f1137143,0xbbb8b2729dbb881e,0x42bb44bba1f289d8,0x8b729d1e42049d24,0x49d5b85482e4888b,0x4abdd8bd43df9d1e,0x545440eab4ab2bab,0xb22bb88ab44ab2e4,0x42bb44bb9d28a1fb,0x88b8b24425b49d24,0xdf2e4840809d1e48,0x7c07c08be43dfa23,0x46440e3b43b6a3df,0x5b0e07ce06602e46,0x20e040e090e06090,0xe062e0870df00fe0,0x3df3e0a03df2e042,0xe03b443b1e6ce0f4,0x8343434e06001e61,0x6b43434337434434,0x38b888b4834431b4,0x80e4848843443388,0x38b8053df83b23df,0x1e31e87884883483,0x8344343838383478,0xbafd2fbb77bb1e84,0x2df4bbae1df0a1df,0x7bbc23dfbe4bb465,0x442ebb78bbb153df,0x4bb4bb4bb4bb74bb,0x4ba3df4474bb44bb,0x4bb2e49bb449bb7e,0xe49bb0e41c2e4bb4,0xe25e42472e242425,0x1dfcafa7fbb22bb1,0x421e4bb44bb3cf1a,0x2bb28bbb72bb720e,0x44bb3e2bb22bb2bb,0x49bb49bb2441e2bb,0x45b1244242bb442,0x10bb2129b015b401,0x41214419bb21448c,0xbb010b10b1019141,0xa1dfdafb7fbb9b9b,0xb1752df1bbce1df2,0x3df9b1419b14414b,0xb8bbb253df9bbbd2,0x19b9b19b8b114bb9,0xb1b83df1bb9b119b,0x14119b119b14414b,0x14141ca3df440e14,0xeaf811dfbb77bb1e,0xe4bb44bbde1dfcbf,0x3df2e4645b4645b2,0xb78bbb353df7bbda,0xbbb440bbb4bb42eb,0x4bb44bb4bb4bb740,0x44bb2e473e49a3df,0x49bb441c49bb44bb,0xa3e46b1e4ca3df0e,0xe2472442a40b40b4,0x8026802e20e48282,0xb4cf88f4fbb22bb6,0xd8084d42442bb44b,0xb2bb28bbb72bb044,0xbb220bb220bb2e2b,0xbb443e244272bb48,0x4432e49bb489bb42,0xdf8b405b2b42b003,0x464463b3b0044ea3,0xb0e43e30040e6404,0x44332b2b36b226b2,0xb722b0e6b4224423,0x443b2b43b8b48b2,0xde045e062e080f5e,0x9060e090e05b0e07,0x2c2e01b4e040e020,0x43b1e6ce0453df00,0x44e06001e61e03b4,0xf7b1e432b5b5302b,0x7b0b3dfdd47bfa3d,0xb3df447b4454457b,0x226b332b3df7b441,0xb3df42b332b2b36b,0xb0e6b42244243443,0x48b2b2b0e41e3722,0xdf443447b2b47b8b,0xb0e6bfa3df443ea3,0x231e434343432231,0x2426b34b3df6b46b,0x2344332b2b372277,0x6b723726b46b2244,0x1e2722422342336b,0x43236b32724422e3,0x72271e242346b323,0x1df4a1dfe41df05f,0x424882dfa52df4fe,0x27726bb03df6b224,0x3df46e272421b6b7,0xb6b2244242a3dfc8,0x6b5b3df6b2244226,0xb3df40304431e272,0x4343a374376b46b0,0x31b0b6b6b030e4a3,0xb2b31e6b2c046b0b,0xdf2e6b1e4344332,0x6b6b336b6b76b36a,0x3493f1e42e37e6b3,0xb36b6b343436b36b,0xf3cb8d8dcb1e6b46,0xdf114335a1df051d,0x41035b1015b33982,0xf8d3033df4141414,0x103311338bcb653d,0x41148b10e4123012,0x93211b1433bd1143,0x4141136b3df13441,0x19141140e1414114,0xb11b0b410121414,0x9dbb22bb1e12c041,0x42442bb44bba1f88,0xb720e42045b8085b,0x2e2bb2bb28bbb72b,0xb48bb3e20bb220bb,0xb4422883e244272b,0x442449bb489bb42b,0x80b802e246b442bb,0x1b3df4636443020b,0x6b34b3df6b46b0b3,0x34343637431b0b0e,0x31e6b2c6b46b0e46,0x2e6b1e4344332b2b,0xb6b753df6b37b3df,0x42e37e6b36b6b336,0x43436b36b3493f1e,0x4431e6b46b36b6b3,0x37242032b3df4030,0x4343a32232c046b2,0xb226b1b0e6b0e4a3,0x22442344332b2b36,0xb2338b6b723720e4,0x422e31e272242236,0x4432343236b32724,0x8a3df793f71e2423,0x2393f737232b32b3,0xf43393f36b3df332,0x8272722727272393,0x88372271e2327344,0x3df4232bc52df33,0x233a63df8723724d,0x3df432382e31e237,0x35b463645b37238b,0xe6b35b3df6b46b0b,0x934343937431b0b0,0xb31b0b6b6ba30e4,0xdf31e6b9b3dfa46b,0x6b1e434433dbf251,0xb853df6b3ab3df2e,0xe37e6b36b6b336b6,0x6b36b348b3df1e42,0x644032e6b46b4343,0x44d32c04263bb3df,0x6b237242034d4030,0x4934343932232c04,0xb32431e24724420e,0x1df36b226b1e20e6,0x2442344337a1df35,0x42236b2338b6b723,0x23432724422e3722,0xfe020062e0a1f8e0,0xe090e055f0e05b01,0x79e05b0e0209060,0x26621e027721e6ce,0xfc7fcb22cb4e0600,0x140f1df8a1df451d,0xbcb3df60f41f52df,0x14410db3df5b1015,0xcb72cb721e03df12,0x1210cb21142b63df,0x3df1421121221220,0xf8c1419460f41d8,0x12212112144160f6,0x12171160f1120e12,0x1010b10b10121914,0x910e42717217172e,0x72271e171f7190e1,0xf9a1df651dfd11df,0x60f41162df141f1d,0xdf12fb3df11eb3df,0x2c63df7727721f03,0x4114211221172114,0xf93f111c3df0c3df,0x1160f11221211260,0x15b3b6163b5b2e17,0xf1910e40b271720b,0xb10b1a1771917160,0x1df3bd7f3b227a10,0xb13b3b13b1143baa,0x7272c3df3b1b0f13,0x117122121142b0f7,0x48b3df0e47141142,0x71160f11b0f11b0f,0xc3dfdca22a3e1221,0x94171dc94c3dfdc3,0xadc1414a06619414,0xf1dcdca51dfcbcb7,0x65b154160e41262d,0x8b48bb53dfdc1414,0x442beb3df48b44dd,0x6ed552e45455c3df,0x66c3df6a22a11ed6,0x941921614967c3df,0x1df66cba11a5b461,0x1064661362df16da,0x8bc53df614164160,0xdffb3df48b0408b4,0x63b0e69c3df448c3,0xac3dfce06601e63b,0xe090e0609080f0e0,0xea1df00fe0209040,0x113df2e042e062e0,0x3b1e6ce0d53df3e0,0x4e06001e61e03b44,0x442b4462df6dc6dc,0x3df2a133df48c3df,0x8be53df28b8ba7bc,0x19119118b448b8b4,0xcc3df710c3df90e4,0x3df1e411a11a60f4,0x343cc3df4134140c,0xb2b20f8b1e4332e4,0x2b3035b2b02b5b38,0xf32b562df71f332b,0x13df42b20f442b71,0x220f03233df20f42,0x1bec3df08b7dc3df,0x3df8bf53df20f323,0x73df48b38b8b33d6,0x20f448bf73df8b4d,0x1f42393237393443,0x321c3df20f931c47,0x71f33020f0b30b40,0xf434ba3df433bd3,0x434320f3431c3df2,0x6dc1e471f4371f43,0x60f911911a22adc6,0x71f4cc3df1994471,0x45c3df4662dfa11a,0x63df333df49c3df4,0x1e4118488b8b48b0,0x8e414418cc3df60f,0xf080fc3df5b88448,0x48082828085b0d3d,0x844289428760f984,0x80b80b8082490df9,0xf1df88e7f8b888b0,0x44490df460f60f44,0xdf84313df48490df,0xe63df8163df88433,0xf842e8488b88b848,0xe80e48490df80e60,0x4860f8460f481e42,0xf01fe02006ce084,0xe090e01d3df0e08,0x77e0905b0e020906,0x4621e024421e6ce0,0xfbb22bb4e0600266,0xb8085b45f1df88f3,0xe422442bb44bb045,0x20bb28bbb72bb720,0xbb9e2bb2bb220bb2,0x2880e24822bb0e48,0xb448229bb0e489bb,0xb42020b80b802926,0x72271e242bb4422b,0x32b2b3035b4045b3,0x3720e4224423443,0xb7723231b4047422,0x31e2722422342338,0x30e4939343439322,0xb31b0b440372426b,0x44233434332c0420,0x3443234323432723,0x3df2e01b1b01e242,0x2c070fa03d3df02d,0x1e05d3df04d3df0a,0xb1df5bd51df05b,0xb05b0770df670f0a,0x4c4c0263df4c005,0x70f70fa4c04c0a0a,0xab3dfda3dfaa3dfa,0x2c070fa70fa2c3df,0x41f0604d04d1e02c,0x1e0704d074d041f6,0x1b0607d3df06d3df,0x463df700404041f6,0x1f670406070790f0,0x46467447641f4]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4)))
def stop_x_8 := toC16 stop_d_8
set_option maxHeartbeats 0 in
theorem stop_n_8 : 318 = stop_d_8.length := by decide +kernel
def stop_d_9 : List (List Nat) := [[y1,y4,yF,y0,y3,y2,y5],[y03,y1,y4,y0,y3,y2,y5],[ya,y1,y4,y0,y3,y2,y5],[y1,y4,y0,yg,y3,y2,y5],[yc,y1,y4,y0,y3,y2,y5],[yi,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y7,y2,y5],[yv,y1,y4,y0,y3,y2,y5],[y0z,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yE,y5],[y0i,y1,y4,y0,y3,y2,y5],[y0a,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yl],[yn,y1,y4,y0,y3,y2],[y1,y4,y0,y6,y3,y2,y5],[y1,y0,y6,y3,y2,y5],[yf,y1,y0,y3,y2,y5],[yL,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,yY,y2,y5],[y1,y4,y0,y3,y2,yo,y5],[yB,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,ye,y2,y5],[y8,y1,y4,y0,y3,y2,y5],[y1,y4,yr,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yb,y5],[yj,y1,y4,y0,y3,y2,y5],[ym,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,y9,y5],[yy,y1,y4,y0,y3,y2,y5],[y1,y4,y0,y3,y2,yh],[yD,y1,y4,y0,y3,y2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 318) (nx := stop_x_8) (decHints stop_P 3037 [0xb1b1b01b0701b4c0,0xc0e070206060fb0f,0x2024c07207707004,0x9f71e027072020,0xa3f6701c67065f77,0x1b02c07072707270,0x72632ff1f62c01b0,0x64c602672066027,0x727701b1b002207,0x202f07213f07214f,0x2c0707270721c07,0x90f2c701b04c1b7,0xb05b1b460df0701b,0xc0e05b0205b05b05,0x202024c07207004,0xd33f24f0d1e0202,0xb0277201b1b02772,0xbfb5b0220701b4c1,0x75b92f7fbfb1b5bf,0xb80ffbfb4c1bfb6c,0x1cfbfb5b96ffb1c5,0xb7fbfb5b86ffb75b,0xc1b5b4c1bfb6c2c5,0x6c5bfb5b90f2cfb2,0xb5b0efb5bb3ffbfb,0x5bfb5bfbfb5b34ff,0x6cfb2c5bfb6c5bfb,0x6c42f44f6ca2f23f,0xf6c85f6c50f6cc3f,0xfb2f43f50f1e6c75,0x2cd3f63f62f52f50,0xf50f64f50f2c6c6c,0xa5f2c6c95f6c2ce3,0xffbfb1e02c6c6c2c,0xf80f080f0fbfbb3,0x74f0e0fb0fb06068,0x29f019fb6f0a6f00,0xcf0701b0701b0b5f,0xfb1e0faf0c6f060f,0xfc5f6de0dfd6f60e,0x1c60660e6f73f84,0xf0707f1c039f6f6f,0x1b02c0706cf17f94,0x607cf649f62c01b0,0xfb5b066069f0659f,0x1bcc75b7fb1b5bfb,0xffbfb1c5b79ffbfb,0xcfb1cfb5bef0df89,0xbfb5bd5ffb75b7d1,0x5b4c1bfbcc2c5b7f,0xfb5b90f2cfb82f1b,0xb0e00f0efb5bcc5b,0xbfb5bfb5b1c5bfb5,0x5fccfb82f5bfbcc5,0x4fcc06fb4fccf5fe,0xc37fcc27fcc1cccc,0x47f1c99fd4f1c1ec,0xcccc82f16fe4fa9f,0xc1c67f1c57f1c82f,0xc82f77f82fccb9fc,0x1b079f80f082fccc,0x1b80f07087f780f0,0xf0c9f61c00efb4c,0x80f0d9f80f701c68,0x2c01b01b02c0780f,0xe00f80f0fbfb1e0,0xfb0fb0d2f697f06,0x811df0b7f00a7f0e,0xc7f0b11df05f0f4f,0x61e0d7f0d11df060,0xff3fe7f6e9ff11df,0x626f60660421dff9,0x8cf06721df600af,0x7f0fb034ffb2e066,0xc1c01c0fb61cfb69,0x921df0e0fb0fb1,0xdf15f03af2af01af,0x1b0701b0600d0e21,0x7d61e0f7f036f070,0xf09cf231df64af0e,0xf6af46f5af80f0f6,0xbfb6066056f7af76,0x7d607d7d608f7d6f,0xcf35f07b31df7d06,0xc1b8af02c070ccfb,0x66090f2c18f01b04,0x675b761b5b1c1c60,0xf6fb5b9af6fb5b1b,0x5b38f675b7dfb628,0xb64c1bfb62c676fb,0xb65b65b90f2cfb61,0xfb61c6d2f65b6fb5,0xe65b65b1c670df6,0xd03f48f0dfb66fb,0x8f0d60d0d658faaf,0xd7d6ed66ed78f0d6,0xedeafdafcafbaf67,0x667d667d67d6ed66,0x1b2fb75bed66ed7d,0x4c1b7272e41df772,0x51df772f41df772,0x72251df151df0e72,0x1b722c27727d1c0e,0x225b90f2c721b24c,0xf5bfb5bfb5bfb5b7,0xbfb727275b7fb70c,0x7272351df7727725,0x551df451df0cf6e2,0x22772277227720cf,0xb1e01e2727651df7,0xfb47fb706060fb0f,0xdf00751df0077070,0x7a51df055f70851,0x1b0701b07040607,0x6c51dfb51df61e07,0xf0e51dfd51df7447,0x61dff51df80f094,0x35f01c646460660,0x6261df60161df61c,0x660fbfb4361df0,0xb775b2c01b01b02c,0xfb5b1b8b75b771b5,0xa8ffbfb5b461dffb,0xc4fb5b661df41c5b,0xfb42c5b761dffb41,0x90f2cfb41b5b4c1b,0xbfb5bfb5b8b5b75b,0x7fb7fb475b45bfb5,0x1df78bfb75bfb45b,0x748b747961df8b86,0xbfa61df47447744,0x61df3e4744774474,0x1df701e4d61df44c,0xf7701b070701b076,0xf670f61df770e61d,0x2c07721c670071d,0xfb0fb1e02c01b01b,0xf007fb7707206060,0x271df0720700171d,0x1df61e0202020202,0x66027726471df37,0x20706571df602672,0xb74ffb1b4c4c1b02,0x1ffb921df41fa7ff,0xc171dffb751dffb4,0xb671df4c1b4c90f4,0x1b41f1b4c1b4c4c1,0x1df41f1e1b4c1b4c,0xf971df41f871df77,0x4cc71dfb71dfa71d,0x1fd71df41f4c1b1b,0xc1b4c1b41fe71df4,0x1e4c1b1b4cf71df4,0xf2c90f2c90f2e2c,0x2c70f90f2c081df9,0xba6ffb2c772c72c7,0x770ffb1af70fb7ff,0x181df72c7fb851df,0xc72c72c72c790f2c,0xf770f2bf1bf70f72,0x770f3bf77581dfb8,0xf23f4c1b72724c1b,0x272fb7811dfe5fb6,0x20d48f2af0d4bf77,0x1b1b721b4c1b2277,0xb772724c4c1b1b4c,0x27272724c1b722d1,0xd0e1b72727272727,0x227720d981dfc8f0,0xa81df7721c721b1b,0xf2c727272727272,0x7722c24c1b721b29,0xa2f1e2721b4c1b22,0x77b81dff4ff5f19f,0x72d03f3af2dc81df,0x71df4c77861df55f,0xf2d0e4c181df74c6,0x7bf6bf72d5bfd81d,0x7191df72d74c4c77,0x77391df77291df3e,0x2d591df4c772d8bf,0xc1b4c1b1e7691df7,0x1b0d1b0d1b9bf0e4,0x4f1e1b4c4c1b4c4c,0xf15f0d05fb4f29f4,0xdfa51df351df0daa,0x1b4c1b2c271df961,0xf0dbbfabf0d90f2c,0xdfc91dfb91dfa91d,0x1df0d2c1b1b2cd91,0xb4c1b2cf91df0de9,0x722c1b1b2c90f2c1,0xbf772fb7720a1df7,0x7721a1df7720e1b9,0x1b22c2727272721c,0xf42f1b221b2c21b2,0x21df0db11df06fb5,0xb4c1b227720d58fe,0xb4c1b1b721b1b721,0xbf2a1df0d6e21b21,0x77221b1b227720dc,0x22a1e2721b4c1b22,0xdac7fc4ffcfc3fa,0x7720da72720daa0d,0xda72a7a1b4c1ba2,0x2a77a7a1ba1c1ba2,0x20daa0d0d2ea27a7,0xa1b1ba27720da727,0x7aa0daa2a7a1b1ba,0xba1ba2ca727a727a,0xc1b2721ba22a2ca1,0x4d11df27fc6f85f4,0x72fb72442468f36f,0x21b4c1b24a1df772,0x1b721b24c1b721b7,0x2772721b271b224c,0x24dbf5a1df470e27,0x28a1df727a1df447,0x221b1b29a1df7727,0x72721c4724aa1df4,0x2721b4c1b2ba1df4,0x1b290f2c72e21b1b,0xa1df7722c24c1b72,0xa1df772772fb772c,0xa1df772ea1df772d,0xb22c21b1b21c772f,0x75f1b221b2c21b21,0x8ff7f8bd7f37ffaf,0x721b4c1b227728b7,0x221b21b24c1b721b,0x1df8b1e271b2721b,0x1df0e728b1b1df0b,0x3b1df7221b1b222b,0xb1e2721b4c1b2727,0xfd6f43f1b24ff1f1,0xf1c7d7d1cf11dfd4,0xdff6f5b1dffb4b1d,0xf8b1df7b1dffb6b1,0xdfa61dfb51df451d,0xf1b771df1be0f371,0xbd81dfc8f1b1bfe0,0xc1b0d1b2a1dfabf1,0xf1b1b79b1df1b1b1,0xdf1b5a1df1b7ab1d,0xf7d1c7d1c1e1b0b1,0x1dfcb1df2e1cbb1d,0xbe0ffb1dfeb1dfdb,0xcbb1df7d7de0f1b1,0xf1b7d1b1c7d1c7d1,0xf1c1df70c1df7de0,0xc1df4c1df3c1dfeb,0x2ce0f1e1b2ce0f75,0xdffbbde0f1b1be0f,0x1df80fbd7c1df6c1,0x1df9c1df1b8cfb8c,0x1df8c7bdbc1df7ac,0xb1df7d0e1c4c1bcc,0xec1dfdc1df7bd7db,0x2c01f70d1dffbfbd,0xf8c2c01f1b8c1b8c,0xfde0dfb2f8c33f32,0x1c7d4af7d1ce9f99,0xf0bfc51df551df7d,0x8c871df8c01f471d,0x5bf981df8c2bf01f,0x1c8c0d8ccbfbbf8c,0x1e8c1b1df8cdbf8c,0xcbd1cbb1df7d1c1c,0x3d1df2d1df1d1df1,0xc01f8c8c01f4d1df,0xf8c7d8c1c7d1c7d1,0x2701f8c8c01f7d01,0xf72fb75d1df77272,0xaf71fe7f47fc5f52,0x1df72277271fbaf6,0x6d1df7721b272797,0x91df7727724c71b2,0x71e272270e27272a,0x728d1df7727d1df7,0x21b21b22c27721c7,0xf1d1dfcb1df71f2c,0x772720e79d1df771,0x2727ad1df7227722,0x9f84f62f8b778b1e,0x74474caf76f4f3fa,0xdffb494f4fbbd1df,0x4a71df47dd1dfcd1,0x91df8b6bf78bb8f7,0x41b8b744748b747b,0xdb1df47440e71b47,0x8f479d1df742d1df,0x44fd1df447443e7e,0x41c4ebf41c40e1df,0xcf442e1df441e1df,0x42c2e4e8f7d1df41,0x4e1dffb42c41b41b,0x6bfb6e1df80f42cf,0x748e1df77e1df71b,0xc40e74c1b9e1df6b,0xf41c4fbf4ae1df41,0xbce1df6b2c43cfe8,0xf2cde1df41b6b4c1,0x4f73f63f6b776b90,0x74474daf7af4f9fe,0x581df76bb71df6b7,0x6b7c91df6b7bf76b,0xf76b7a1df46b46b7,0xdfeb1df41e6b2b1d,0x774cf7e8f47743d1,0xbfe1df6b2e476b6b,0x77246b6b40f1df46,0x2721b2fb7721f1df,0xf1df7723cf771b27,0x21b22c27721c7722,0xfe6fd3f72272c21b,0xeaf56f60f421df16,0x27c71df72277260f,0xe27272d91df77277,0xf4d1dffb1df60f6,0xf72277274cf1e726,0x274f1df727273f1d,0x49f64f8b778b1e27,0xd47d08f7d426f57f,0x35f4fb5f1df74477,0xf477f1df6f1dffb4,0xb8bf78b3bf74d71d,0xdf4748b747e91df8,0x741b8b3b1df74aa1,0x747d7d47440e71b4,0x1df3f1df74fd1df4,0xffbf4ebf49f1df8f,0x1c47447bf1dfaf1d,0xd447d44774741c47,0xb41b42c2e41c1c47,0xb472cf1df4722c41,0xdf4721b272721b2f,0x27d74ef1df472df1,0x272c21b21b22c277,0xd40af67f7cfe3f72,0x4e71df42244247d7,0x27242f91df772772,0x247d7d41e272270e,0x47224427240e1df4,0xb1e27247d4271c47,0xb9f59f95f1b4c4c1,0x1df1c7d7d1c721df,0x71dfc61df261df65,0xff1df4c1b4c1b4c5,0xb4c4c1b591df4c1b,0xb4c1b4c1b1c1b0d1,0xad1df1c7d7d1c1e1,0xc4f1dffe1df2e1df,0xc7d1c7d1c4c1b1b4,0x2c4c1b1b4c4c90f4,0x90f90f2c002df90f,0xe4c90f2c90f2e2c,0xfa5f2c772c72c72c,0x1c7d7d1c8cf77f69,0xf72c7d61df361df7,0x72c72c790f2c691d,0xf71c7d7d1c72c72c,0x71c7d770f1df1c]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 31 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[y1,y4,y0,y3,y2,y5]]
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 31) (nx := stop_x_9) (decHints stop_P 64 [0xf1fa3f4c65f09f4c,0x7d02f13f7d14f32f,0xc90f96f92f33f24f,0x4f4cb3f90f4c86f4,0x2f4c44fa2f4c23f3,0xc85f4cc3f4c7d4c4,0xb2f7d43f75f7d1e4,0x4c4c90f63f62f52f,0x90f64f7dd3f7d90f,0x90f95f90f4ce3f4c,151997516]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11574711753299567367
def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 20) (p3 := 52) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128063__k13

theorem PEqualNP.Outside.V_meta_128063__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574711753299567367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574711753299567367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128063__k13.upper, PEqualNP.Outside.V_meta_128063__k13.lower⟩
