import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129271__k13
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


def wBank : List (List Nat) := [[0xcccccccc00000000,0xff00ff00,0xcccccccc00cc00cc,0xaaaaaaaa00000000,0xaaaaaaaa00aa00aa,0xcc00cc00cc00cc,0xcccccccc,0xffffffffff00ff00,0xff00ff0000000000,0xffffaaaaffff0000,0xffffccccffff0000,0xaa00aa00aa00aa,0xcccc0000cccc0000,0xaaaaaaaa,0x8888888888888888,0xfffff0f0fffff0f0],[0xff00ff00000000,0xcc00cc00cc00cc00,0xffffffff00cc00cc,0xa0a0a0a0a0a0a0a,0x33003300ff00ff00,0xf000f000f000f0,0xcccc0000cccc,0xfff0fff0fff0fff0,0x33330000ffff0000,0xcccccccccccc0000,0x3333333300000000,0xccccc0c0ccccc0c0,0xff00f000ff00f000,0x55005500ff00ff00,0xffffffffffff0000,0x44444444cccccccc],[0xccccccccffccffcc,0xc0c0c0c0c0c0c0c,0xf000f000ff00ff00,0xff33ff3300000000,0xff00ffff00ff00,0xffff00000000,0xaaaaaaaa00880088,0xf0f0f0f00000000,0xaaaaaaaaaaaa0000,0x5500550055005500,0xff000000ff0000,0xaaa0aaa00aa00aa,0x55550000ffff0000,0xffff0000,0xffffffffcccc0000,0xaaaaaaaa88888888],[0xffccffccffccffcc,0xaa00aa00aa00aa00,0xff000000ff000000,0xcccccccc00880088,0xf5f5f5f500000000,0x22222222aaaaaaaa,0xcccccccc44444444,0xfffffffff0f0f0f0,0xffffffffcccccccc,0xc0c0c0c0c0c0c0c0,0xcccccc00cccccc,0xaaaa0000aaaa0000,0xf0fcf0fcf0fcf0fc,0x8888888800000000,0x2222222222222222,0x3333000033330000],[0xaaaaaaaa88880000,0xffffffff00aa00aa,0x8888aaaa8888aaaa,0xff33ff33ff00ff00,0xffffff00ffffff00,0xffccffccff00ff00,0x44444444cc44cc44,0xaaaa0000aaaa,0xcc44cc44cc44cc44,0xffaaffaaffaaffaa,0xff00f000ff00f0,0x8888888800880088,0xf0f0f0f0f000f00,0xf0faf0faf0faf0fa,0xaaaaaaaa22222222,0xffccff00ffccff00],[0xf000f000f000f00,0xcccccccc00cc0000,0xaaaaaaaa00aa0000,0xccffccff00000000,0xf000f000f000f000,0xaaaaeeeeaaaaeeee,0xcc00cc00ff00ff00,0xfffff0f000000000,0x88888888,0xccc0ccc0ccc0ccc0,0x5555000055550000,0xff000000ff00,0x33333333cccccccc,0x3300330033003300,0xffffffff00ff0000,0xffff000000000000],[0xffaa0000ffaa0000,0x33333030fffff0f0,0x33333333ff00ff00,0xaaaaaaaaffaaffaa,0xcc00cccccccccc,0xaaaa2222aaaa2222,0xf0f00000f0f0000,0xffffffffff00f000,0xc4c4c4c4c4c4c4c4,0xaa22aa22aa22aa22,0xccccccccc0c0c0c0,0xff0fff0fff00ff00,0xff55ff5500000000,0xffffccccffffcccc,0xffc0ffc0ffc0ffc0,0x44cc44cc44cc44cc],[0xff88ff88ff88ff88,0xa8a0a8a00880088,0xfcf0fcf00cc00cc,0xcc00cc,0x88008800880088,0xaa00aaaaaaaaaa,0x22222222aa22aa22,0xf0f0f0f0fffff0f0,0xf0fff0f0f0fff0f0,0xffffffff33003300,0xffffffffff000000,0xffaaffaaff00ff00,0xfcfcfcfcfcfcfcfc,0x3030303030303030,0xff00ffccff00ffcc,0x22aa22aa22aa22aa],[0xcc00cc00cccccccc,0xaa88aa88aa88aa88,0xff22ff22ff22ff22,0x3333ffff00000000,0xdddddddd00000000,0xf030f030f030f030,0xf3f3f3f300000000,0xff00ff00ffaaffaa,0xf050f050f050f050,0xff00ff00ffccffcc,0xf300f300f300f300,0xcc00cc0000000000,0xaa00aa0000000000,0xff003300ff003300,0x3300ff003300ff00,0x5555550055555500],[0x4444444444444444,0xffffaaaaffffaaaa,0xf500f500f500f500,0x33333030ff33f030,0xcc0ccc00cc0ccc,0xff0fff00000000,0xaa00aa00aaaaaaaa,0xcc44cc44cccccccc,0xff00ff00cc00cc,0x22222222ff22ff22,0xff33ff00ff33ff00,0x3333303033333030,0xcceeccee00aa00aa,0xaaeeaaee00cc00cc,0xc0c0c0c0cccccccc,0xfcfcfcfc00000000],[0xffffcccc00000000,0xf3f3f0f0f3f3f0f0,0xcccccccccc00cc00,0xaa00aa,0xff00ff0033003300,0xaa00aa00,0xcc00cc00,0xaa00aa00000000,0xcc00cc00000000,0xffff0000ffffff00,0xaaaaaa00aaaaaa00,0xffaa0000ffaa,0xcccccc00cccccc00,0xfafafafafafafafa,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c],[0xcececece0a0a0a0a,0xff00ff00ffffff00,0xfffff0f000ff00f0,0xcc00ccffccffcc,0xccc0ccc00cc00cc,0x2222222200220022,0x88aa88aa00aa00aa,0x3333333333330000,0x77007700ff00ff00,0xff00ff0055005500,0xcccccccc44cc44cc,0xaaaaaaaa22aa22aa,0xffffffff0c0c0c0c,0xfffff0f0,0xff000000ff00ff00,0xeeeeeeeecccccccc],[0xffffffff0a0a0a0a,0xcfcf0000cfcf0000,0xfcccfcccfcccfccc,0xc000c000c000c,0x55ff000055ff0000,0x7700770077007700,0xf5f0f5f0f5f0f5f0,0xc0ccc0ccc0ccc0cc,0xcccc00cccccc00cc,0xff0fff00ff0fff00,0xf555f55500000000,0xccccc0c0,0xaa00aa0000aa00aa,0xcc00cc0000cc00cc,0xff33f030ff33f030,0xa0a0a0aff0aff0a],[0xf0f0f0f0f000f000,0xf0fff0fff0f0f0f0,0xdd00dd00ff00ff00,0x88888888aaaaaaaa,0x88aa88aa88aa88aa,0x88cc88cc00cc00cc,0xeeeeeeeecceeccee,0xf300f300ff00ff00,0xffffff00000000,0x33ff33ff00000000,0xffffff00,0x2222222200000000,0xcccc0000cccccccc,0x77770000ffff0000,0xffffffff88888888,0xffff000000ff0000],[0xff00ff00f000f000,0xff00ff00ff000000,0xeeeeeeeeeeeeeeee,0xccc0ccc0ccc0ccc,0xc000c000c000c000,0xaafa22f2aafa22f2,0xc0c0ccc0c0c0ccc0,0xc4c0c4c0c4c0c4c0,0xc000c000c000c0,0x88cc88cc88cc88cc,0xcc0ccc0ccc0ccc0c,0xaa00ff00aa00ff00,0xffffaa00ffffaa00,0xff55ff00ff55ff00,0xffff0000ffff00,0xfafaf0f0fafaf0f0],[0x5544550055445500,0x8888cccc8888cccc,0xcc88cc88cc88cc88,0xf0f0fff0f0f0fff0,0x5550555055505550,0xc0c0ccccc0c0cccc,0xfcf0fcf0fcf0fcf0,0xcc00cccccc00cccc,0xeeeeaaaaeeeeaaaa,0xf000ff00f000ff00,0xff005500ff005500,0xff00ffaaff00ffaa,0xfcccfcccff00ff00,0x88888a8a00880a8a,0x33333030ff33ff30,0x44444444cc44cccc],[0xcc00c000cc00c0,0xace0ace0ace0ace,0xaff0aff0a0a0a0a,0xcff0cff0c0c0c0c,0xff00f000fffff0f0,0xffccff00,0x22228888aaaa,0xaaaa000000aa,0xffffffff0000,0xa000a00ff00ff00,0xa0a0a0acececece,0xfff5fff5ff00ff00,0xaa00aaffaaffaa,0xaaaaaaaa00aa00a0,0xcccccccc00cc00c0,0xa0a0a0a000a000a],[0xc444c444cc44cc44,0x2222222288888888,0x33cc33ccff00ff00,0xeeeeeeee22222222,0x33333300ff33ff00,0x3333333300220022,0x3333333300330000,0xfafafafaf0faf0fa,0xffffaaaaffff00aa,0x55aa55aaff00ff00,0x5555555500440044,0x5555555500550000,0x55555555cc44cc44,0xcc00c000cc00c000,0xcc00cc00cc000000,0xfffffffff500f500],[0xccffccff00cc00cc,0xeeeeaaaacccc0000,0xffccffccffccff00,0xcececece0ace0ace,0xf0f0f0f0f0fcf0fc,0xffccfcccff00f000,0xfffff0f0ff00f000,0xffff0c0cffff0000,0xff22ff22ff00ff00,0xcceecceecccccccc,0xcccc,0xffff000033330000,0x22222222,0xcccccccceeeeeeee,0x8888aaaa,0x33003300bb00bb00],[0xaaaaaaaa0000aaaa,0xaaaaaaaaaa00aa00,0xcccc0000,0xffff0000ffffcccc,0x55005500dd00dd00,0xcccccccc0000cccc,0xfc00fc00fc00fc,0xff00cc00ff00cc,0xff00ff00f000f0,0xff00ff00ff0000,0x55ff55ff00000000,0xffccffcc,0xfff0fff0,0xcccccccc00000c0c,0xcccccccc000000cc,0xaaaaaaaaaaaa],[0xcccc00000000,0xcccccccccccc,0xaaaaaa00aaaaaa,0xff00ff0f00000000,0xffffffff00ff00f0,0xc0c0c0c00000000,0xffffffffcc00cc00,0x2222aaaa2222aaaa,0xf3f3f0f0fffff0f0,0x33333300ffffff00,0xffff8888ffff0000,0x8888aaaa00000000,0xaaaaaaaaaa000000,0xcccc000000000000,0xcccc4444cccc4444,0xccccc0c000000000],[0xcfcccfcc0f000f00,0xffffffff0f000f00,0xffffffff0f0f0000,0xffffffff22222222,0xffffffff33330000,0xcccccccc08080808,0xcccccccccc000000,0xccccffff00000000,0xfcfcfcfcf0f0f0f0,0xff00ffffff00ff00,0xffffff00ff00ff00,0x8a8a8a8a8a8a8a8a,0xf2f2f2f2f2f2f2f2,0xcfff0000cfff0000,0xf3330000f3330000,0x3000300030003000],[0xaafaaaf0aafaaaf0,0xc0c0c000c0c0c,0x44cccc0044cccc,0xc0c0c000c0c0c0,0xcc44cc00cc44cc,0xf0fff000f0fff0,0xfa00f000fa00f0,0x3322ffaa3322ffaa,0x5505550055055500,0x5550fff05550fff0,0x555f0000555f0000,0x55aa55aa55aa55aa,0x55f055f055f055f0,0xaaaaff00aaaaff00,0xaaf0aaf0aaf0aaf0,0xaafa00f0aafa00f0],[0xc0c0ffc0c0c0ffc0,0xccc0c0c0ccc0c0c0,0xf3f0fff0f3f0fff0,0xcccc0044cccc0044,0xd5c0d5c0d5c0d5c0,0xff00aaaaff00aaaa,0xffaa3322ffaa3322,0xffc0c0c0ffc0c0c0,0x44004400440044,0xfa00fa00fa00fa,0xff00aa00ff00aa,0x30f030f030f030f0,0x4400440044004400,0xa0f0a0f0a0f0a0f0,0x5500ff005500ff00,0x5555505055555050],[0xaaa0aaa0aaa0aaa0,0xaaaaffaaaaaaffaa,0xaaeeaaeeaaeeaaee,0xaaffaaaaaaffaaaa,0xafaaafaaafaaafaa,0xafafaaaaafafaaaa,0xc8c8c8c8c8c8c8c8,0xfcfcf0f0fcfcf0f0,0xcccc8888cccc8888,0xeeaaeeaaeeaaeeaa,0xfa00fa00fa00fa00,0xff00aa00ff00aa00,0xffaaaaaaffaaaaaa,0xffaaff00ffaaff00,0xfaf0faf0faf0faf0,0xfff0f0f0fff0f0f0],[0x88888a8a0088008a,0x8a8a8a8a00880088,0xff00f00000ff00f0,0xcc0ccc,0xaa22aa2200220022,0xcc44cc4400440044,0x33330000cccc,0xcccccccc0000,0xf5fff5ff00aa00aa,0xaa00aaff00ff00,0xcc00ccff00ff00,0xcc0ccc00000000,0xf0fff0fffff0fff0,0x22002200aa88aa88,0x22222222aa22aaaa,0x33003300bb88bb88],[0x33003300cc00cc00,0x33003300ff88ff88,0x33003300ffccff00,0x33223322ff22ff22,0x3333333388888888,0x33333333cc00cc00,0x33333333f030f030,0x33333333ff33ff00,0x3333ccccffff0000,0x33ff33ffff00ff00,0x33ff3fff00000000,0x44444444ff44ff44,0x550055007700ff00,0x55005500ff88ff88,0xf0f0f0f000c000c0,0x55ff55ffff00ff00],[0x66666666cccccccc,0x8888aaaa008800aa,0x8888aaaa0088aaaa,0xaaaaaaaa008800aa,0xaaaaaaaa00a800a8,0xaaaaaaaa00aa0022,0xaaaaaaaa00aa0088,0xc4c4c4c4ccc4ccc4,0xcccc4444cccccc44,0xeeeeeeee00ee00ee,0xdddd0000ffdd0000,0xffff2222ffff0022,0xf0f0f0f0f0faf0fa,0xf2f2f2f2f0f2f0f2,0xf5f5f0f0fff5f0f0,0xaaaaaaaa22aa2222],[0xaaaaaaaa88880088,0xc4ccc4cc00cc00cc,0xcc00c000cccccccc,0xccccc0c000cc00c0,0xff33ff3f00000000,0xffffffff00cc00c0,0xffffffffcc00c000,0xccccc0cc00cc00cc,0xffcc3300ffccff00,0xcccccccc00cc0044,0xcceeccee00ee00ee,0xcfcfcfcf00cc00cc,0xeeeeeeee00cc00cc,0xeeeeeeee22ee22ee,0xffffffff00cc0000,0xf3f3f0f0fff3f0f0],[0xcccccccc44cc4444,0xcccccccc66666666,0xcccccccccc00c000,0xdddd8888ffff0000,0xf5f5f5f500c400c4,0xf5fdf5fd00cc00cc,0xfdccfdccf500f500,0xff00f000ffccfccc,0xff33f33300000000,0xffffffff00cc0ccc,0xff00ff0033cc33cc,0xff00ff0055aa55aa,0xff33cc00ffff0000,0xff55aa00ffff0000,0xffff00003333cccc,0xfffff0f000cc00c0],[0xfffff0fc00cc00cc,0xbbbbaaaa33bb00aa,0xaaaaaa,0xcccccc,0x2222aaaa,0x88aa88aa,0xaa00aaaa,0xaa22aa22,0xaa88aa88,0xcccccccceecceecc,0xc0ccc0cc,0xc4c4c4c4,0xcc00cccc,0xcc44cc44,0xcccccc00,0xaaaaaaaaaaaa2222],[0xf0f0f0f0fcfcf0f0,0xff00ffaa,0xff00ffcc,0xff0aff0a,0xff0cff0c,0xff0fff00,0xff22ff22,0xff33ff00,0xff88ff88,0xcccccccccc,0xc0ccccccccc,0xf00ff00ff00,0x3300ff00ff00,0xcccc000000cc,0xc000ccccccccc,0x220022aaaaaaaa],[0x88008888888888,0x880088aaaaaaaa,0x880088cccccccc,0xaa0000aaaaaaaa,0xaa00aa88aa88aa,0xaa00aacceeccee,0xaaaaaa00000000,0xcc0000cccccccc,0xcc00cc00cc0000,0xcc00cc00cccccc,0xcc00cc0ccc0ccc,0xcc00cc88cc88cc,0xcc00ccaaeeaaee,0xcccccc00000000,0xcccccc00cc00cc,0xccffff00cc00cc],[0xfc00fcfcfcfcfc,0xff0000aaffaaaa,0xff0000ccffcccc,0xff0000ffffff00,0xff00ccffffcccc,0xff00f0fffff0f0,0xff00ffcccccccc,0xffaaff00000000,0xffccff00000000,0x3000300ff00ff00,0x3030000ffff0000,0x8080808cccccccc,0x8cc08cc08cc08cc,0xaff0aff00000000,0xc000c00cccccccc,0xc0c0000cccccccc],[0xc0c0c0c000c000c,0xc0c0c0cff0cff0c,0xcff0cff00000000,0xf000f00cfcccfcc,0xf030f030f000f00,0xf0f0f0f000c000c,0x22002200aa00aa00,0x22002200aaaaaaaa,0x22002200ff00ff00,0x22220000aaaaaaaa,0x2222aaaa00000000,0x22aa22aaaaaaaaaa,0x330033003300ff00,0x33003300bbaabbaa,0x33003300ffccffcc,0x3300ffff33003300],[0x33303330fff0fff0,0x33330000bbbbaaaa,0x33330000ff330000,0x33330000ff33ff00,0xc0c0f0f00000f0f0,0x33333333f0f0f0f0,0x3333bbbb00000000,0x3333ff3300000000,0x33cc33cc33cc33cc,0x33ff0000ffff0000,0x44004400cc00cc00,0x44cc44cccccccccc,0x55445544ffccffcc,0x55550000ff550000,0xa0a0f0f00000f0f0,0xf5f5f0f0fffff0f0],[0x5555555544440000,0x55ff0000ffff0000,0x88008800ff00ff00,0x88880000aaaaaaaa,0x88aa88aa00000000,0x88ff88ff00000000,0xaa000000aaaaaaaa,0xaa00aaaa00000000,0xaa22aa2200000000,0xaa22aa2222222222,0xaa88aa8800000000,0xaaaa000000aa0000,0xdddd0000ffff0000,0xff550000ffff0000,0xaaaaaaaa00220022,0xaaaaaaaa22002200],[0xaaaaaaaa22220000,0xaaffaaaa00ff0000,0xbb33bb3300000000,0xbbaabbaa33003300,0xbbbbaaaa33330000,0xc0ccc0cc00000000,0xc4c4c4c400000000,0xcc000000cccccccc,0xcc00cccc00000000,0xcc44cc4400000000,0xcc44cc4444444444,0xcccc000000cc0000,0xcccc0000eeeeaaaa,0xcccc0000ffccff00,0xcccccc0000000000,0xcccccc00cccc0000],[0xf3f30000ffff0000,0xff003300ff00ff00,0xff330000ffff0000,0xffff00ccffff0000,0xffffcc00ffff0000,0xff0cff0cff00ff00,0xf0fcf0fcf0f0f0f0,0xffffcccc33330000,0xcccccccc000c000c,0xfcfcfcfcf0fcf0fc,0xffffccccffff00cc,0xcccccccc0c000c00,0xcccccccc0c0c0000,0xccccccccffff0000,0xccffcccc00ff0000,0xffffccffffff0000],[0xccffccffccff0000,0xdd55dd5500000000,0xf030f030f000f000,0xf3f3f3f3f300f300,0xf5f5f5f5f500f500,0xfcfcfcfc00fc00fc,0xff000000ffaaaaaa,0xff000000ffcccccc,0xff00ff00ffff0000,0xff00ff3300000000,0xff00ffaa00000000,0xff00ffcc00000000,0xff03ff0300000000,0xff0aff0a00000000,0xff0aff0a0a0a0a0a,0xff0cff0c00000000],[0xff0cff0c0c0c0c0c,0xff0fff0000000000,0xff22ff2200000000,0xff22ff2222222222,0xff33ff0000000000,0xff33ff0033330000,0xff33ff33f030f030,0xff33ff33ff330000,0xff77ff7700000000,0xff88ff8800000000,0xffaaaaaaff000000,0xffcc0000ffccffcc,0xffccccccff000000,0xffccff0000000000,0xffccff00cccc0000,0xffccffcc00cc00cc],[0xffccffcc55445544,0xffccffccffcc0000,0xffff0000cccccccc,0xffff0000ff00ff00,0xffffcccc00ff00cc,0xfffffff0ff00ff00,0xfffff0f033333030,0xffffff0000ff0000,0xffffff0033333300,0xffffffff00880088,0xffffffff00fc00fc,0xffffffff00ff00cc,0xffffffff22aa22aa,0xffffffff44cc44cc,0xffffffff77007700,0xffffffffcccc00cc],[0xffffffffcccc4444,0xfffffffff300f300,0xffffffffff003300,0xffffffffff005500,0xff77ff77ff00ff00,0xf0fff0f0fffff0f0,0xc0c0c0c,0xaaaa0000,0xffff000055550000,0xf0f0f0f0fcfcfcfc,0xfcfcfcfc,0xffffcccc,0xff00ff00ff00,0xff0000ffff0000,0x7777777700000000,0x8800880088008800],[0xaa00aaaaaa00aaaa,0xaaaa000000000000,0xcc00ff00cc00ff00,0xdd00dd00dd00dd00,0xf0f0ffff00000000,0xf0fff0ff00000000,0xfc00fc00fc00fc00,0xff00cc00ff00cc00,0xffccffcccccccccc,0xffffff00ffff0000,0xff00ff000000ff00,0xff00ff00cc00cc00,0xff00ffff00000000,0xffccffcc00000000,0xfff0fff000000000,0xffff00ff00000000],[0xffff333300000000,0xffff555500000000,0xffffff0000000000,0xffffffff0000aaaa,0xffffffff0000cccc,0xffffffff0000ff00,0xffffffffaa00aa00]]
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

def n1_T : Nat := 0x2c2c2c2c2c2c2c2c
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by
  simp only [n1_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n1_B n0_B n0_L (by decide +kernel)
def n1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,0x20]
def n1_QM : List Nat := [1,2,0x10,0x40,0x80]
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

def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x20]
def n2_QM : List Nat := [1,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 := lowSearch n2_B n2_l2 (by decide +kernel)

def n3_T : Nat := 0x3e3e3e3e3e3e3e3e
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n3_B n0_B n0_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,4,8,0x10,0x20]
def n3_QM : List Nat := [1,0x40,0x80]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 1 1 7 5 3 8 0x1249 0x7fff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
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

def n4_T : Nat := 0x6a6a6a6a6a6a6a6a
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n4_B n0_B n0_L (by decide +kernel)
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,8,0x20,0x40]
def n4_QM : List Nat := [1,4,0x10,0x80]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 1 1 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n4_d3_0 := decStates n4_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 2 [0x2e0]) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x6e6e6e6e6e6e6e6e
def n5_R : List Nat := [0,1,2]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxHeartbeats 0 in
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n5_B n0_B n0_L (by decide +kernel)
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,8,0x20,0x40]
def n5_QM : List Nat := [1,0x10,0x80]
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

def n6_T : Nat := 0x7e7e7e7e7e7e7e7e
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,0x10,0x20,0x40]
def n6_QM : List Nat := [1,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 3 6 2 4 0x555 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0,11,7,1,2,9,6,10,15,8,3,12]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d2_0 := decStates n6_I wBank 10 3 [0xae0b56c71c40714]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 0 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxHeartbeats 0 in
theorem n6_len2 : 3 = n6_d2.length := by decide +kernel
def n6_d3_0 := decStates n6_I wBank 10 3 [0x1c43c0e1e098f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 3) (nx := n6_x2) (decHints n6_P 4 [0x21]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxHeartbeats 0 in
theorem n6_len3 : 3 = n6_d3.length := by decide +kernel
def n6_d4_0 := decStates n6_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4_0 : LevelN true n6_T 4 n6_d4_0 := levelStep_fast (nl := 3) (nx := n6_x3) (decHints n6_P 12 [0xba9280176543]) n6_cfg n6_l3 n6_len3 rfl (by decide +kernel)
def n6_d4 : List (List Nat) := n6_d4_0
theorem n6_l4 : LevelN true n6_T 4 n6_d4 := n6_l4_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 := lowSearch n6_B n6_l4 (by decide +kernel)

def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,0x20,0x80]
def n7_QM : List Nat := [1,2,0x10,0x40]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d2_0 := decStates n7_I wBank 10 1 [7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 0 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 := lowSearch n7_B n7_l2 (by decide +kernel)

def n8_T : Nat := 0x8a808a808a808a8
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,0x20,0x80,0x800]
def n8_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n8_d3_0 := decStates n8_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 0 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0xaf80af80af80af8
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n9_B n1_B n1_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x200,0x800]
def n9_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[0]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d4_0 := decStates n9_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 2 [0x5e0]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 := lowSearch n9_B n9_l4 (by decide +kernel)

def n10_T : Nat := 0xafc0afc0afc0afc
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0x3333333333333333,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n1_B n1_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n10_QM : List Nat := [1,2,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n10_d4_0 := decStates n10_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x5e0]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 := lowSearch n10_B n10_l4 (by decide +kernel)

def n11_T : Nat := 0xafe0afe0afe0afe
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x800]
def n11_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n11_d3_0 := decStates n11_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 0 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x2ac02ac02ac02ac0
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000]
def n12_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d4_0 := decStates n12_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 2 [0x4e0]) n12_cfg (LevelN_nil true n12_T 3) rfl rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 5 := lowSearch n12_B n12_l4 (by decide +kernel)

def n13_T : Nat := 0x2aee2aee2aee2aee
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x800,0x2000]
def n13_QM : List Nat := [1,0x10,0x100,0x400,0x1000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[0]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 := lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x2cec2cec2cec2cec
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n14_B n1_B n1_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000]
def n14_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0x5e0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x2cfc2cfc2cfc2cfc
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n15_B n1_B n1_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d4_0 := decStates n15_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4_0 : LevelN true n15_T 4 n15_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 2 [0x5e0]) n15_cfg (LevelN_nil true n15_T 3) rfl rfl (by decide +kernel)
def n15_d4 : List (List Nat) := n15_d4_0
theorem n15_l4 : LevelN true n15_T 4 n15_d4 := n15_l4_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 5 := lowSearch n15_B n15_l4 (by decide +kernel)

def n16_T : Nat := 0x2efc2efc2efc2efc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n16_B n6_B n6_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000]
def n16_QM : List Nat := [1,2,0x100,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[0]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n16_d5_0 := decStates n16_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 2 [0xafe0]) n16_cfg (LevelN_nil true n16_T 4) rfl rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 := lowSearch n16_B n16_l5 (by decide +kernel)

def n17_T : Nat := 0x3eee3eee3eee3eee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n17_B n3_B n3_L (by decide +kernel)
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n17_QM : List Nat := [1,0x10,0x100,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d4_0 := decStates n17_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 2 [0x4e0]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 := lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0x3efc3efc3efc3efc
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n18_B n6_B n6_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[1]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n18_QM : List Nat := [1,2,0x100,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n18_d5_0 := decStates n18_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 2 [0xcfe0]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x3efe3efe3efe3efe
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n19_B n3_B n3_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n19_QM : List Nat := [1,0x100,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d4_0 := decStates n19_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 2 [0x5e0]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 := lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0x6aea6aea6aea6aea
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n20_B n4_B n4_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x2000,0x4000]
def n20_QM : List Nat := [1,4,0x10,0x100,0x400,0x1000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n20_d4_0 := decStates n20_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x8e0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 := lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0x7efe7efe7efe7efe
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := [(0xff00ff00ff00ff00,5,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n21_B n6_B n6_L (by decide +kernel)
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[],[0],[0,1],[1],[1,0],[0,1,0]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n21_QM : List Nat := [1,0x100,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 7 13 3 8 0x1249249249 0x7fffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d5_0 := decStates n21_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 2 [0xcfe0]) n21_cfg (LevelN_nil true n21_T 4) rfl rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 := lowSearch n21_B n21_l5 (by decide +kernel)

def n22_T : Nat := 0xa8c8a8c8a8c8a8c8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n22_B n7_B n7_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,0x40,0x80,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n22_d4_0 := decStates n22_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 := lowSearch n22_B n22_l4 (by decide +kernel)

def n23_T : Nat := 0xa8cca8cca8cca8cc
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [4,8,0x40,0x80,0x800,0x2000,0x8000]
def n23_QM : List Nat := [1,2,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d3_0 := decStates n23_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 0 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 := lowSearch n23_B n23_l3 (by decide +kernel)

def n24_T : Nat := 0xaac8aac8aac8aac8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d3_0 := decStates n24_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 0 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 := lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xacecacecacecacec
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x2000,0x8000]
def n25_QM : List Nat := [1,2,0x10,0x100,0x200,0x1000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 0 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 := lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0xaefcaefcaefcaefc
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0x5555555555555555,3,[1,2,3],false),(0x3333333333333333,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,4,5,6,7,9,10,11,13,15],[0,1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,0x100,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[0,2,3,1]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n26_d3_0 := decStates n26_I wBank 10 2 [0x1f074291e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxHeartbeats 0 in
theorem n26_len3 : 2 = n26_d3.length := by decide +kernel
def n26_d4_0 := decStates n26_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 2) (nx := n26_x3) (decHints n26_P 4 [0x3210]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 5 := lowSearch n26_B n26_l4 (by decide +kernel)

def n27_T : Nat := 0xeac8eac8eac8eac8
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[],[0,2]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n27_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 10 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xa8fca800a8fca8
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[1,0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n28_B n8_B n8_L (by decide +kernel)
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[],[1]],[3,5,7,10,11,12,13,14,15,19,21,23],[0,1,2,4,6,8,9,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x20,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000]
def n28_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n28_d4_0 := decStates n28_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 1 [0]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 := lowSearch n28_B n28_l4 (by decide +kernel)

def n29_T : Nat := 0xaaaf8c80aaaf8c8
def n29_R : List Nat := [0,1,2,3,4]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,4,12),(4,1,17)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0x3333333333333333,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,4,2,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0x3030303030303030,4,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n29_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 8) n29_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n29_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 2) n29_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 4) n29_B n1_B n1_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[3,6,7,11,12,13,14,15,17,19,21,23,25,27],[0,1,2,4,5,8,9,10,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,0x40,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000]
def n29_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 6 6 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0,1,2,5,3,4,6]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n29_d5_0 := decStates n29_I wBank 10 1 [0xda3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5_0 : LevelN true n29_T 5 n29_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 6 [0x1e355]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_d5 : List (List Nat) := n29_d5_0
theorem n29_l5 : LevelN true n29_T 5 n29_d5 := n29_l5_0
def n29_x5 := toC16 n29_d5
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
def n29_d6_0 := decStates n29_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l6_0 : LevelN true n29_T 6 n29_d6_0 := levelStep_fast (nl := 1) (nx := n29_x5) (decHints n29_P 18 [0x67e01e41e21e11e0,0x1e27e1000]) n29_cfg n29_l5 n29_len5 rfl (by decide +kernel)
def n29_d6 : List (List Nat) := n29_d6_0
theorem n29_l6 : LevelN true n29_T 6 n29_d6 := n29_l6_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 7 := lowSearch n29_B n29_l6 (by decide +kernel)

def n31_T : Nat := 0xaf8fff00af8fff0
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,0,8),(4,3,19)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0xcccccccccccccccc,6,[0,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n31_B n16_B n16_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,3,16,17,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def n31_QM : List Nat := [1,2,4,8,0x10000,0x20000,0x40000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n31_d6_0 := decStates n31_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6_0 : LevelN true n31_T 6 n31_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 2 [0x22fe0]) n31_cfg (LevelN_nil true n31_T 5) rfl rfl (by decide +kernel)
def n31_d6 : List (List Nat) := n31_d6_0
theorem n31_l6 : LevelN true n31_T 6 n31_d6 := n31_l6_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 := lowSearch n31_B n31_l6 (by decide +kernel)

def n33_T : Nat := 0x2ac0eec02ac0eec0
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,10,26)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[3,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0x8888888888888888,4,[2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n33_B n15_B n15_L (by decide +kernel)
  · exact mkSlice (w := 4) n33_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 1) n33_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 16) n33_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 8) n33_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 18) n33_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 3) n33_B n5_B n5_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[6,7,9,10,11,13,14,15,22,23,25,27,29],[0,1,2,3,4,5,8,12,16,17,18,19,20,21,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n33_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 7 7 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0,1,2,3,6,4,5,7,8]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 10 2 [0x32178623e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 10 [0x331e61e53e422]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
def n33_x5 := toC16 n33_d5
set_option maxHeartbeats 0 in
theorem n33_len5 : 2 = n33_d5.length := by decide +kernel
def n33_d6_0 := decStates n33_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l6_0 : LevelN true n33_T 6 n33_d6_0 := levelStep_fast (nl := 2) (nx := n33_x5) (decHints n33_P 16 [0xe1de05e2721e11e0,0x1e3835]) n33_cfg n33_l5 n33_len5 rfl (by decide +kernel)
def n33_d6 : List (List Nat) := n33_d6_0
theorem n33_l6 : LevelN true n33_T 6 n33_d6 := n33_l6_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 7 := lowSearch n33_B n33_l6 (by decide +kernel)

def n34_T : Nat := 0x2aeeffcc2aeeffcc
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,27,31),(3,0,8),(4,1,17)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n34_B n16_B n16_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,25,27,29],[0,1,4,5,16,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000]
def n34_QM : List Nat := [1,2,0x10,0x20,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 1 1 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n34_d6_0 := decStates n34_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l6_0 : LevelN true n34_T 6 n34_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 2 [0x20fe0]) n34_cfg (LevelN_nil true n34_T 5) rfl rfl (by decide +kernel)
def n34_d6 : List (List Nat) := n34_d6_0
theorem n34_l6 : LevelN true n34_T 6 n34_d6 := n34_l6_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 7 := lowSearch n34_B n34_l6 (by decide +kernel)

def n35_T : Nat := 0x3eeefcec3eeefcec
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,6,[4,2,1,3],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0x5050505050505050,4,[1,3,4],false),(0xaa00aa00aa00aa00,5,[1,2,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xff000000ff000000,4,[0,1,2],false),(0x3333333333333333,4,[0,2,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x5050000050500000,3,[1,3],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n35_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 20) n35_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 9) n35_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 24) n35_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 20) n35_B n0_B n0_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(3,0,1)]),(6,[(0,0,1)]),(6,[(2,0,1)]),(6,[(2,0,1),(2,2,3)]),(7,[]),(8,[]),(9,[]),(0,[(2,0,2)]),(10,[]),(0,[(2,1,2),(2,0,4)]),(11,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27,28,29],[0,1,4,8,9,16,20,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,0x20,0x40,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000]
def n35_QM : List Nat := [1,2,0x10,0x100,0x200,0x10000,0x100000,0x1000000,0x40000000,0x80000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 18 18 1023 22 10 1024 0x40100401004010040100401004010040100401004010040100401 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[1,4,5,0,3,2,11,13,6,7,21,18,19,20,15,12],[23,8,22,10,9,16,17,14,24]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d4_0 := decStates n35_I wBank 10 6 [0x47d318a83e9c671,0x154c21507d388a86,0x508e2a2ba47308e4,0x2bc2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 2 [0x8b1]) n35_cfg (LevelN_nil true n35_T 3) rfl rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 6 = n35_d4.length := by decide +kernel
def n35_d5_0 := decStates n35_I wBank 10 7 [0x3c5457cae2a1c657,0xae2a0fa533047d2,0x42a15cc1178a872,3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := levelStep_fast (nl := 6) (nx := n35_x4) (decHints n35_P 45 [0x16b280b9b5b15028,0x1b1e15500221b47b,0xaba96b280b2b2929,0x502ba2811bb]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 7 = n35_d5.length := by decide +kernel
def n35_d6_0 := decStates n35_I wBank 10 6 [0x7e1f8fc7d1f87c3e,0xa8370307e1c8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := levelStep_fast (nl := 7) (nx := n35_x5) (decHints n35_P 171 [0xb787872727be6333,0x63361e87e23b73,0x5b12b44411955907,0x63360100a91e0729,0xcb474b554b100144,0x73644b411144473b,0x6b55707007736763,0x7637360070001441,0x55710014443b7736,0xe2822141171e474b,0xb7b1e11e02022282,0x10501e1a2e01b0bd,0x11e01e]) n35_cfg n35_l5 n35_len5 rfl (by decide +kernel)
def n35_d6 : List (List Nat) := n35_d6_0
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := n35_l6_0
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 6 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 6) (nx := n35_x6) (decHints n35_P 27 [0x1e51b00aae30b1e3,0x40105505b52b447b,0x1e50]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 8 := lowSearch n35_B n35_l7 (by decide +kernel)

def n36_T : Nat := 0xa8a8ccc8a8a8ccc8
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,5,21)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xff00ff00ff00ff,5,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n36_B n22_B n22_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[3,6,7,10,11,14,15,19,21,23,27,29,31],[0,1,2,4,5,8,9,12,13,16,17,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,0x40,0x80,0x400,0x800,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def n36_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d5_0 := decStates n36_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5_0 : LevelN true n36_T 5 n36_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 2 [0x5e0]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_d5 : List (List Nat) := n36_d5_0
theorem n36_l5 : LevelN true n36_T 5 n36_d5 := n36_l5_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 := lowSearch n36_B n36_l5 (by decide +kernel)

def n37_T : Nat := 0xaac8eec0aac8eec0
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xcccccccccccccccc,5,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false),(0x4444444444444444,3,[2,3,4],false),(0xffff0000ffff,4,[1,3,0,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xf0f00000f0f00000,3,[0,1,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 2) n37_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n37_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 4) n37_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 20) n37_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n37_B n7_B n7_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[(1,1,2)]),(0,[(3,0,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[6,7,9,10,11,13,14,15,19,22,23,25,27,29,31],[0,1,2,3,4,5,8,12,16,17,18,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n37_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 9 9 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[2,0,1,5,4,3,6,7,12,20,9,8,11,14,18,15],[16,13,17,10,30,29,35,36,43,91,19,31,21,23,25,24],[38,37,39,62,77,52,56,22,79,78,53,57,81,95,71,34],[28,33,72,50,44,82,41,49,47,51,48,42,55,58,60,63],[97,68,69,73,105,84,86,85,27,100,45,107,98,26,40,46],[96,99,61,76,74,75,70,80,102,106,93,94,92,59,65,32],[64,103,87,89,54,90,101,88,83,67,104,66,173,186,109,110],[108,113,123,124,122,125,130,138,140,142,146,143,147,144,145,181],[157,158,183,163,160,116,187,114,164,159,117,148,176,118,132,119],[131,165,155,182,120,127,121,126,166,154,177,167,111,168,178,175],[179,172,184,152,129,180,137,139,141,153,174,128,156,171,185,133],[170,169,134,149,161,150,162,115,151,112,135,136]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d3_0 := decStates n37_I wBank 10 11 [0x14162509e0a82c61,0x744c1f855014c87,0x383a289541d13065,0x18739240c398923,0x403a39474370c043,5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 0 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxHeartbeats 0 in
theorem n37_len3 : 11 = n37_d3.length := by decide +kernel
def n37_d4_0 := decStates n37_I wBank 10 99 [0x14c3058d21d08e4d,0x2c69014e8058d20,0x28ca0282c6c05405,0x14163291a0282c6,0x31b01701416348fc,0x350740b134550141,0x405416348ca0a82c,0xb13455054163501,0x52ac962782c4d3a4,0x1d2c2590e4ab2582,0x29643a58cb2b10bc,0x14b82c80a593a80,0x482a1d165641e8aa,0x134390e8b2108745,0x68b2220744d03c3a,0x14c0c238153182e1,0x54b43782a5923815,0x2a53310152591e0,0x28152d0ca0a968eb,0x2a4b13c0c054c65,0x3415299d80a92c60,0xaa0a9684f054a67,0x5c1514d661daca3b,0x24b3b85e2a8544e1,0x171bcb2b38bc6008,0x4300524e1b829298,0x78139681f1de1496,0x7969691d9e03e030,0x5a8960611e4e0e48,0x1096b60ed6b1f02e,0x1c5905cc52982e6,0x31270727896459,0x11a32938321949c3,0x5c3b5b45e191544e,0x2593c8392cade3b5,0x661d8c01c92cac0e,0x55c476738ed701d9,0x348182c9240c1649,0x3030592c82e060b2,0x25ae40612cf30309,0x7ae83b5cc5e63018,0xdc1914d7617aea2,0x60535dc760b8c04b,0x55270dc2494c171,0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 11) (nx := n37_x3) (decHints n37_P 31 [0x2b2baa8b81b1b876,0x7b6b388a3afb3b6b,0x1b7b2b5b4b4b5b4b,3]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxHeartbeats 0 in
theorem n37_len4 : 99 = n37_d4.length := by decide +kernel
def n37_d5_0 := decStates n37_I wBank 10 179 [0x343211c9e0a88e5b,0x960282c5d014162,0x2c4f054162d82a0b,0x16278520b13c2a0,0x2a0b13c650589c2d,0x4320589e0602c4d1,0x1e3f02c4f2341627,0x44e05c16258920b1,0x5b2782a2d96c5505,0x22d96c3b16c9e150,0x4f2ac5e060b64f0e,0x31d80a6196c492ac,0x2f02a0596d781f98,0x416c1702cb614816,0x14ba0a80a5b014e,0x380a5b044052e920,0x2a5b0e87a1d0fc1,0x24152d9200a96c2a,0x1c0a96c5a054b61,0x6c3b054b61882a5b,0x4b60602a4b044152,0x2a5b0c8152d8180a,0x152d9220a96c490,0x36108545b5e47e22,0x45b2442a27872151,0x5e1287ebd0fc170a,0x12d8521096c2904c,0x1096c32084b62d04,0x15ecb6060a04f124,0x1f91c3f0308e2782,0x39205b0a4902f2f8,0x1785a0a4bc378f41,0x24bcbe8525b03829,0x524f0e4292d8761,0x6cc60a4b6148fc0c,0x4bc568525e05c292,0x367a0fd7e1f89214,0x45b0c45a2f02e7a1,0x5a2781e2d13c3916,0x6bf8fc17168b6220,0x1f9882f23c7c478f,0x79e23f05c0e2d98a,0x625e05c312d9d23,0x6ceb1f89218978ad,0x47c0b8765b05d802,0x11f8aa3f2a87c32,0x76107ec18fd821fb,0xe4b6190725b6147,0x20725b244392d892,0x30c3f31c7e7a8fc4,0x7c17044b67b0225b,0x23f3c87e750ecf71,0x4f164760b8b25b16,0x42795a0613cf8030,0x613c490309ec381,0x10309e0b8184f13c,0x220184f03c0c2792,0x705c0c2d82e0612c,0xfc1b1fb103f3207,0x723f3e07ec48fcac,0x61913d8a1f9243f3,0x3f2347e220644f03,0x58fc1c1fb163f3e8,0x1923f2b87e3f0fcf,0x1e300bc701f9da3f,0x6c68fd8c1f892301,0x1d9d82f13c7e248f,0x3c76c70ecc61d9e6,0x4760b8645b3d8767,0x76370ec17124b657,0xaa3e05c76c78]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 := levelStep_fast (nl := 99) (nx := n37_x4) (decHints n37_P 561 [0xb2b4b6b7b53bae0f,0x6650c585b00118b1,0xf0fac8673e69fb1c,0xc30303063cc15bc9,0x2c11330fb36b2e0d,0xb3b1dc633b1ec935,0xb2f33514b01f3632,0x30066775b7337333,0x37b0b30b301f330b,0x62d2c2f31d0dfc1c,0xb69b254c333c11f3,0xb7ab73d537766748,0x25b9b721008ab721,0xb521f5d3b54dbb14,0xd7d56c5cb6d5ca53,0x2d2fdbcdbd6ad9d8,0x31fed7cdd6974e67,0x200f41f4cfd6d639,0x64624223e0f10f42,0x7c651f77320f4d14,0xd30f1e012431f124,0x50f71f261f40f43b,0x30b4248c12ad2246,0x3370f360f01d81f1,0x91f24db80f1e000f,0x2581f13a1f91f90f,0x3d280f37d30f7cc4,0xe2f4b1f39d0249c,0x41f35e03ecf0f35e,0x1f2f2f1423103c1f,0x3cb0f1a0fe1fbb1d,0x347154111c0f60f0,0xab66676225162341,0xf1f4eb471a0f3566,0xf02f79b722747a1f,0xdd2c32f022f57712,0x2ff1f77370f061eb,0x1313142302f66771,0x242413513c0f1341,0x32450d6cc1f2cb20,0x13324032442f1241,0x18d322452f035242,0x520fb0f8c9c3590f,0x40538c55fd62fd0f,0x301ed2c03f03552,0x2f2232d472fcd31e,0xf0221e022350f48,0x7221e73592f43e04,0x6336766221e6fc5c,0x223e771fe1f362f6,0xe722354a2f10fd1f,0x330b0c0b30b30221,0xbc333ac]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxHeartbeats 0 in
theorem n37_len5 : 179 = n37_d5.length := by decide +kernel
def n37_d6_0 := decStates n37_I wBank 10 31 [0x7e0b0fc161788e3f,0x51d80a3f02c7e2d8,0x847e098fc2a1f82,0x7c661f8a03f08476,0x43f1687e148fc901,0x1c8ec3b1f8623f03,0x78183f0305e088fc,0x47e248fc321f95a3,0x441f81e3f2447e0b,0x171d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6_0 : LevelN true n37_T 6 n37_d6_0 := levelStep_fast (nl := 179) (nx := n37_x5) (decHints n37_P 993 [0xf084f02042011000,0x38ba31e030003094,0x3361913b0321ffb0,0xc060301e1cc32c36,0xb63c3611b7e15b04,0xc4f033b4fa4f3036,0x11e4f3d4f3244213,0x311193181117b030,0xf4f04b331c36362b,0x3415f43205f11303,0x330c39b3ab335322,0x201100035d1e3d0f,0x5c000503013f0204,0xdb0cb25f06c7c3e0,0x5112bb44d42231f1,0x3e1db110000f1533,0xf2235f8e2bd9d1b8,0x20facfd66ed3e223,0x692f8da22ffccd6c,0xd66b2b610fbc6bd,0x150545f0ddd0f30f,0x552f5533244255f1,0xd35dd32f4b58c40f,0xf065f02001102235,0x260f02202303075,0x6464111204602400,0x422e122120426464,0xf641210460424242,0x7d01e164646bb485,0x33d7e1b1f03070f0,0x4a5f1140495f08c3,0x380f4234342223f2,0xc5f11404b5f02242,0x425322e5f4d5f424,0x210113522422435,0x111003050cb09c24,0xbfddc1100f111ec0,0x4c2f201f119c13fe,0xd53350022d2f4f5f,0xf5c0eb060fa2feca,0xf5bb0f70fc0f1da0,0x2442e1f11533cd82,0x2d0b0b0016f506f5,0xf7b5b1f51f30301d,0x1011511f550f8d61,0x5030f2f026f02042,0xed90f1e1ad00111,0x36f402c1f001111e,0x46f30072f02200,0x43f0033f0062f5,0x11000ac53f3e02d0,0x66f0220056f4020,0x3e030a0f0005012f,0xf01e11e2ab5fc63f,0x2151f083f0c0f073,0xf93f7e14e276f221,0x9c086f040f9ba3,0x291f4a6f496f21db,0xf111db1e15335112,0xf01e150b6f092fb3,0x6191b0f0d3f060c3,0x7e1a1f5d6f565c6f,0xf080f10f6f3fe3f6,0x2442135004f050e6,0x4f1934e181f5f6f5,0x50c34f55624f6bc1,0x7f42a2f33f222022,0x7f2424023c3f1410,0x5027f04343471f41,0x5f0f15153d93f8b5,0x25237f5421c5141f,0x4f5533554f0d44f4,0xeb72feb043f05336,0xcd3f1cb147f7d73f,0x57f00424220f74f4,0x2442542f36d367f5,0x14177f2472f1f040,0x2242424242e23e3f,0x4f383f3530304343,0x423322f313187f30,0x3f3397f52f342,0x4f42e0f04050f324,0xf4241e24141a7f32,0x1f322e2f44b7f354,0xfd1f3b2f03c7f301,0xf3131d7f334f3a3,0xf333533364f42423,0x2f7c74f53fdc7790,0x1f3363f02f44e7f8,0x4708ff7f79d7b3f6,0x2273c37f3f14f7bb,0x434332f3344f2]) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_d6 : List (List Nat) := n37_d6_0
theorem n37_l6 : LevelN true n37_T 6 n37_d6 := n37_l6_0
def n37_x6 := toC16 n37_d6
set_option maxHeartbeats 0 in
theorem n37_len6 : 31 = n37_d6.length := by decide +kernel
def n37_d7_0 := decStates n37_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7_0 : LevelN true n37_T 7 n37_d7_0 := levelStep_fast (nl := 31) (nx := n37_x6) (decHints n37_P 46 [0x21f27b42f2cc113c,0xd24cacbd0f2c6b4d,0xb0c12b1ab1fb3b15,0x94b27cbb218b1b19,0x5b85c6d1c26c2]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_d7 : List (List Nat) := n37_d7_0
theorem n37_l7 : LevelN true n37_T 7 n37_d7 := n37_l7_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 := lowSearch n37_B n37_l7 (by decide +kernel)

def n38_T : Nat := 0xeaaac888eaaac888
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 8) n38_B n27_B n27_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[2]],[3,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,0x80,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n38_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n38_d4_0 := decStates n38_I wBank 10 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 1 [0]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 := lowSearch n38_B n38_l4 (by decide +kernel)

def n40_T : Nat := 0x3bbb3abaff88f000
def n40_R : List Nat := [0,1,2,3,4,5]
def n40_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,8,12),(3,4,12),(4,3,19),(5,1,33)]
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,8,[4,5,3,2,1],false),(0xf0f0f0f0f0f0f0f,8,[0,4,3,5,1],false),(0xffff0000ffff0000,7,[0,3,2,5,1],false),(0xaaaa0000aaaa0000,6,[1,3,5,2],false),(0xcccccccccccccccc,7,[0,4,3,2,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,4,3,5,1],false),(0xffff0000ffff,7,[0,2,3,5,1],false),(0xa0a00000a0a00000,5,[1,3,5],false),(0x888800008888,4,[5,2,3],false),(0x880000008800,3,[2,5],false),(0xff00ff0000000000,4,[0,4,2,1],false),(0xffffffff,5,[3,4,1,0,2],false),(0xffff00000000,4,[0,2,3,1],false),(0xff0000000000,3,[0,2,1],false),(0x8800880088008800,4,[4,2,5],false),(0xff000000ff00,5,[0,2,5,1],false),(0xff00ff00ff00ff,6,[0,5,4,2,1],false),(0xf000f000f000f,5,[0,5,4,1],false),(0x505000005050000,3,[3,5,1],false),(0xf0000000f0000,3,[0,5,1],false),(0x303030303030303,4,[4,5,0,3],false),(0x333300003333,4,[2,5,0,3],false),(0x8080808080808080,4,[4,3,5],false),(0x5555555555555555,5,[3,4,2,5,1],false),(0xa0a0a0a0a0a0a0a0,6,[4,5,3,1],false),(0xf0f00000f0f00000,6,[0,3,5,1],false),(0xf0f00000f0f0000,5,[0,3,5,1],false),(0xaaaaaaaa,4,[3,4,1,2],false),(0xcccccccc,4,[3,4,0,2],false),(0xc0c00000c0c0,4,[0,3,5],false),(0xf000f000f000f00,4,[0,4,5,1],false),(0xf000f000f000f0,4,[0,5,4,1],false),(0x505000005050,3,[3,5,1],false),(0x555500005555,4,[2,3,5,1],false),(0xcccc0000cccc0000,4,[0,3,2,5],false),(0xc0c0c0c0c0c0c0c,4,[0,4,3,5],false),(0xc000c000c000c00,3,[0,4,5],false),(0xa0a00000a0a0,4,[3,5,1],false)]
set_option maxHeartbeats 0 in
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n40_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 17) n40_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 2) n40_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 4) n40_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 21) n40_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 3) n40_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 11) n40_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 40) n40_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 32) n40_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 40) n40_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 11) n40_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 7) n40_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 5) n40_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 20) n40_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 16) n40_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 1) n40_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 2) n40_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 6) n40_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n40_B n25_B n25_L (by decide +kernel)
  · exact mkSlice (w := 4) n40_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 4) n40_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n40_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 18) n40_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 2) n40_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 10) n40_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 5) n40_B n5_B n5_L (by decide +kernel)
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(5,[(3,2,3)]),(18,[]),(19,[]),(3,[(2,1,2)]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[(1,1,2)]),(25,[(1,1,2)]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(3,[(0,0,2)]),(0,[(2,0,1)]),(1,[(2,1,3)]),(31,[]),(1,[(2,2,3),(2,1,3)]),(32,[]),(1,[(2,2,3),(2,1,5),(2,1,3)]),(33,[]),(2,[(3,1,3)]),(1,[(2,1,3),(0,1,3)]),(1,[(3,3,4)]),(6,[(0,3,4)]),(1,[(0,3,4)]),(1,[(2,0,3)]),(6,[(0,0,3)]),(1,[(0,0,3)]),(4,[(1,1,4)]),(34,[]),(0,[(3,1,2)]),(3,[(2,1,2),(2,0,4)]),(0,[(3,1,2),(2,4,5)]),(2,[(1,1,3)]),(3,[(1,1,2)]),(3,[(0,1,2)]),(0,[(0,1,2)]),(3,[(3,0,2)]),(3,[(2,0,2)]),(0,[(3,1,4)]),(0,[(0,1,4)]),(25,[(0,2,3)]),(2,[(3,1,4)]),(2,[(3,1,4),(2,3,5)]),(2,[(3,1,4),(1,3,5)]),(1,[(0,1,3)]),(1,[(2,2,3),(0,1,3)]),(1,[(0,1,3),(1,2,5)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(24,[(2,1,2)]),(1,[(3,2,3),(2,1,5)]),(1,[(2,2,3)]),(24,[(3,1,2)]),(24,[(3,1,2),(2,3,4)]),(35,[]),(1,[(2,2,3),(2,1,4)]),(1,[(2,2,3),(0,1,4)]),(1,[(0,1,4),(1,3,5),(2,2,3)]),(1,[(2,2,3),(2,1,5)]),(1,[(2,2,3),(2,3,4)]),(1,[(1,2,3),(0,3,4),(2,5,6)]),(1,[(3,3,4),(2,2,3)]),(1,[(2,2,3),(1,3,4)]),(1,[(1,3,4),(0,0,5),(2,2,3)]),(1,[(2,2,3),(0,3,4)]),(1,[(0,3,4),(2,1,5),(2,2,3)]),(1,[(2,1,4),(2,0,5),(2,2,3)]),(1,[(0,1,4),(2,3,5),(2,2,3)]),(1,[(2,2,3),(0,0,3)]),(1,[(2,0,3),(2,2,3)]),(1,[(0,0,3),(2,1,5),(2,2,3)]),(7,[(2,1,2)]),(1,[(2,2,3),(2,0,4)]),(1,[(0,0,4)]),(1,[(2,2,3),(0,0,4)]),(26,[(1,1,2)]),(1,[(3,2,4),(1,3,5)]),(1,[(1,2,3),(0,1,5)]),(1,[(0,1,3),(1,2,3)]),(1,[(3,3,4),(1,2,3)]),(1,[(0,3,4),(1,2,3)]),(36,[]),(1,[(2,0,3),(1,2,3)]),(1,[(0,0,3),(1,2,3)]),(1,[(3,0,3),(2,0,2)]),(24,[(0,1,2)]),(1,[(2,1,2)]),(1,[(2,1,2),(1,3,5)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,3,5)]),(1,[(1,3,4)]),(1,[(0,3,4),(1,2,5)]),(1,[(3,2,4)]),(1,[(2,3,4)]),(1,[(0,1,3),(2,2,5)]),(1,[(0,1,2),(3,3,4)]),(1,[(0,3,4),(0,1,2)]),(1,[(3,3,4),(2,1,5)]),(1,[(0,3,4),(2,1,5)]),(1,[(2,1,4)]),(1,[(0,1,4)]),(37,[]),(1,[(0,1,4),(1,3,5)]),(1,[(3,2,4),(2,1,5)]),(1,[(1,2,4),(0,3,4)]),(1,[(1,2,4)]),(1,[(3,3,4),(2,3,4)]),(1,[(1,3,4),(0,3,4),(2,5,6)]),(1,[(2,3,4),(1,2,5)]),(1,[(1,3,4),(0,3,4)]),(1,[(1,3,4),(0,0,5),(0,3,4)]),(1,[(1,3,4),(0,0,5)]),(1,[(2,1,4),(0,3,4)]),(1,[(2,1,4),(2,0,5),(0,3,4)]),(1,[(2,0,4),(0,3,4)]),(1,[(3,3,4),(1,0,4),(3,5,6)]),(1,[(2,1,4),(2,3,5)]),(1,[(2,1,4),(1,3,5)]),(1,[(2,1,4),(2,0,5)]),(1,[(0,1,4),(2,3,5)]),(3,[(1,0,2)]),(1,[(3,2,4),(1,0,5)]),(1,[(3,2,4),(2,3,5)]),(1,[(1,2,4),(3,3,5)]),(1,[(1,2,4),(0,3,5)]),(1,[(0,0,3),(2,1,5)]),(1,[(0,0,3),(1,2,5)]),(1,[(0,0,3),(2,4,5)]),(1,[(2,0,2)]),(1,[(2,0,2),(2,3,5)]),(1,[(2,0,2),(1,3,5)]),(1,[(2,0,4)]),(1,[(2,0,4),(2,3,5)]),(1,[(2,0,4),(1,3,5)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[12,13,14,15,19,23,24,25,26,27,28,29,30,31,33,35,36,37,39,41,43,44,45,48,49,51,52,53,55,56,57,59,60,61],[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,20,21,22,32,34,38,40,42,46,47,50,54,58,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t := mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def n40_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x100000000,0x400000000,0x4000000000,0x10000000000,0x40000000000,0x400000000000,0x800000000000,0x4000000000000,0x40000000000000,0x400000000000000,0x4000000000000000,0x8000000000000000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 156 156 1073741823 34 30 1073741824 0x40000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001000000040000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_P : List (List Nat) := [[14,24,8,4,10,16,17,20,2,0,22,1,15,9,3,7],[25,11,19,6,30,5,23,31,12,29,36,32,61,51,33,53],[60,26,50,44,70,28,47,57,13,38,74,45,43,62,59,18],[49,156,157,40,54,48,114,98,463,46,21,162,169,75,172,443],[393,176,168,167,310,191,178,160,164,170,76,103,69,161,173,177],[179,189,369,41,152,107,158,180,171,163,166,174,183,184,182,252],[335,574,220,223,228,305,241,283,150,159,181,175,185,190,187,188],[579,192,195,309,403,462,477,215,232,546,376,504,552,95,108,34],[165,186,497,194,235,239,193,258,259,298,364,378,392,423,422,572],[479,586,361,151,106,366,377,224,221,227,251,270,281,211,320,322],[374,327,144,73,122,484,509,470,205,229,219,196,246,254,198,269],[271,255,293,311,312,300,347,358,399,404,410,465,204,461,532,639],[478,480,482,578,491,389,222,216,240,295,242,63,524,233,243,234],[605,248,256,257,276,289,282,291,540,409,297,326,299,296,515,319],[120,345,348,212,371,375,379,386,395,511,420,421,447,382,502,27],[533,130,35,352,414,208,209,206,263,264,199,197,203,272,273,278],[292,301,304,362,370,391,405,407,406,469,513]]
def n40_d4_0 := decStates xRoots6 wBank 10 3 [0x30acd401c001c4d4,0x80309580386]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n40_P 0 []) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxHeartbeats 0 in
theorem n40_len4 : 3 = n40_d4.length := by decide +kernel
def n40_d5_0 := decStates xRoots6 wBank 10 36 [0x1004b601c2b018d6,0x44029ca4985a568e,0x2d467000943540a1,0x25b000389780d848,0x50070002b358071c,0x198565e044198567,0x2b2d8073282b358,0x8566b08a1596c7e,0x3c01c001c8d501c4,0x15ac81fc5e1fa499,0x62b82e184ad13c61,0x3e760127f95c0488,0x240212cec024480,0x47e97804804071d8,0x4c033b002644bc00,0x670140004c760121,0xa098ce04809098,0x1d804800201d809,0xf000403b00a0004,0x3243b82404804668]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 := levelStep_fast (nl := 3) (nx := n40_x4) (decHints n40_P 7 [0xb1fb1f6d0e7d6d6d]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := n40_d5_0
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := n40_l5_0
def n40_x5 := toC16 n40_d5
set_option maxHeartbeats 0 in
theorem n40_len5 : 36 = n40_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 36) (nx := n40_x5) hs n40_cfg n40_l5 n40_len5 rfl
def n40_d6_0 := decStates xRoots6 wBank 10 48 [0x5071932dc221ccb7,0x384a80c6b8c26597,0x18be0882b018f60,0x31ea3080c5e856,0x5c070880635c1c00,0x5800c5e8ce0e00c6,0x401498131d0013d8,0x2016009ec0480605,0x13d41b400013d43,0x36028027a8d0028,0x139c0a0000500525,0x1402802738120280,0x4f606c10004f50,0x25ba020096e24026,0x4b740c012dd0200,0x7a8063f8027b0e40,0x6f004f50441f004,0x9ec0481c009dc00,0x76330012dc043300,0x12c009ea0212c009,0x13d804650013d802,0x348027a8083480,0x4f600869004f50,0x440008009ec24006,0x34013d448010013d,0x9ea668025b8046,0x402654013d402200,0x38025a804240027a,0x410012dc9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_0 : LevelN true n40_T 6 n40_d6_0 := n40_g6 (decHints n40_P 53 [0x6d11a36d6da36161,0xb722b711716c2b61,0x7d106121f6b726,0x4ce02bc1f25b2001,0xa0f0040]) (by decide +kernel)
def n40_d6_1 := decStates xRoots6 wBank 10 48 [0x1004e70b80f004cf,0xa5799c0096e0796,0x2bc0f0082d3b40f4,0x200084831f85905a,0x785c658bd001062f,0x5f210cb95e2320e5,0x344240b3d8341d0,0x50165f066098167e,0x1402cf633c0b2d90,0x1ce19828059ea018,0x107c0b3b80a0500b,0x6c03812018169301,0xd00b3d90b0d00b3,0x63a9eccc0165f00e,0x110c2d9991dc0704,0x1380a8a8e20297c0,0x4f5184052f407000,0x30c40296a000c402,0x1d014f50981d014f,0x1e80483a029ce000,0x2000053d42001005,0xa768380000a7a84,0x280001525024000,0x297a5900a5b80e,0x5c022ccb5668772c,0xe0004a1ea0e3365,0x10d128b619c942dc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_1 : LevelN true n40_T 6 n40_d6_1 := n40_g6 (decHints n40_P 68 [0x1f60b01f40df2b2a,0x6fb6fb55a720df2b,0x55fb5fdb0f60f7a,0x2be2fa7d1f7b1404,0x551e06b77b3e09b0,0x1b8614036e2f2b74,0xc0f16c0f5]) (by decide +kernel)
def n40_d6_2 := decStates xRoots6 wBank 10 48 [0x54384a2d404128b6,0x6a590205b8042516,0x983b400050983,0x21216e098485b814,0x30242cc4c090b708,0x20485b9981216e2,0x4cd090b7010242d8,0x18041216a010485b,0x37344242dcd0090b,0xee078485bb38121,0x3090b6080242d424,0x2a5b8380012a6b8c,0x33cbe1190f2f8672,0x4388fc390e25f01c,0x402b2f8224402b3d,0x1597c11000159ec8,0x4f6328220acf6000,0x71941597c2084415,0x7501c2b2d8410acb,0xe5a16e110005a1,0x50084c2e404130ba,0x7a038e45b8003917,0x42d4fc0019d2,0x41f1f8010085a9f8,0x2d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_2 : LevelN true n40_T 6 n40_d6_2 := n40_g6 (decHints n40_P 101 [0xf46660c65a0f63e0,0x117b91112e021fa0,0x1f7b1100f115b15b,0xfec761570f117de,0xf51d0f8d7510f61d,0x80f5151e0f154f80,0xfe0f66c51e0f1f1f,0x56c666c6dd0f1180,0xfd1f00f606010655,0x7546fbdb4d1f10e1,0xdb]) (by decide +kernel)
def n40_d6_3 := decStates xRoots6 wBank 10 48 [0x40f8fc000040f8fc,0x227e0b88897a0100,0x8041d8fc0002f4,0x28b3c5e8003b17a,0x4353f000108353f,0x4c97c0106a5e8004,0x992f404264be12c,0x333e5e8683f97c00,0x18050ed171a02f43,0x285b8b80a17a010,0x2050fc07c142f512,0x78000d20a1ea0008,0x143d4000bc143,0x5e934000287a904,0x4bd44c142f43305,0x5197a003445e800d,0x183b85c060ad001,0x41d8020305700002,0xa0183b8000bc1,0x84d97801030568,0x31f4931fc0224cbd,0x7a060c2569fc3e92,0x3f002450bd001142,0x2070347600825834,0x101a3f026068bc02,0x40]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_3 : LevelN true n40_T 6 n40_d6_3 := n40_g6 (decHints n40_P 103 [0x2230a35059940454,0x22cb9b229b22b2b7,0xf2f02b75e0abb2d8,0xfa70b1535b9a76bb,0x20ffb7a77fb30f20,0x31f0b1f777fb1e7,0xf1e1a183c8a2b71e,0xe271a1aaa03faa02,0x5440002b2b27c9b2]) (by decide +kernel)
def n40_d6_4 := decStates xRoots6 wBank 10 48 [0x4011152f040068bc,0x7a0216e5e0a48b17,0x170bd009a52f5a41,0x4d317a050b856814,0x8622f404188be00,0x37b4e3e8143115e0,0x5121dc0220c9d6a0,0x317c0db545eb523b,0x463f026118be00c4,0x1f80208c5f004020,0x645c462f82001046,0x6a291fe5f2302317,0x2e01f2f4110741f3,0x60f9f80481c0f9d8,0x7ced0101f2f84800,0x5a8ac0f96a048220,0x20011ab3f0d207c,0x20580e9dc203585f,0xe074ee4641d2dc0,0x17c240060e9ec048,0x52f897074b50981d,0x5c01006161da01b5,0x2f8020b0ad0102c2,0xa28d978d7234]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_4 : LevelN true n40_T 6 n40_d6_4 := n40_g6 (decHints n40_P 75 [0x71e04427c27c4222,0x405bb232014272,0x4c04060f1e2f27,0x227b5b3b2221041f,0x5b05b5b01005bb0f,0x2700bbbb7b7b700,0x270]) (by decide +kernel)
def n40_d6_5 := decStates xRoots6 wBank 10 48 [0x11dd1c1f804470be,0x167e3603eb5e3ba3,0x412cfc008031,0x259f801008259f8,0x700200c0e3f02001,0x201c7e0000201c7,0x4ae02400038ec008,0x13645e3623f01269,0x422f00a000423b00,0x16c5f06c21178010,0x1354af024d42b884,0x276814000d27681,0x37809204ae028002,0x4020067e02413006,0xcbd0800400cfc00,0x76824010066e8a20,0x900ccf0240200c,0x197c04890019dc09,0x32f83300cbc0cc0,0x1dc048e0019dc4e0,0x5000262f44102403,0x7c4e84c5f0041317,0x4800098de000262,0x104c5f00013178,0x7885098ba008262f,0x4c3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_5 : LevelN true n40_T 6 n40_d6_5 := n40_g6 (decHints n40_P 90 [0x3c22000c1f0451f4,0xb222b2b2229b223c,0xb27221e35e20db25,0x29b25b22430df2b5,0x23f272b7db79013f,0xdb12fb0f60f2bb0,0x64f02b7b12f2b41e,0x7b100041e0db22f0,0x4407b7b047b0]) (by decide +kernel)
def n40_d6_6 := decStates xRoots6 wBank 10 48 [0x41f9b31f83c098ba,0x2917c288a45eb6,0x144522f051148be0,0x4078a4570122915c,0x790d1f9b61f9b51f,0x5f0d00217c4f0085,0xbe6e0042f9b7010,0x21f80d8085e03602,0x6e000042f8020000,0x21f805000021,0x3010bc0cc042f820,0x87e372010087e06,0x2f836010be358020,0x5e0320217c35008,0x10be6e8042b81901,0x217c430085f1080,0x42f89f010be0d0,0x5808570ae0217c50,0xa010ae024042b9b,0x15c0216c438085b0,0x6208042d86b010b6,0x74de0085d0860216,0x4d010ba1dc042]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_6 : LevelN true n40_T 6 n40_d6_6 := n40_g6 (decHints n40_P 85 [0x7db7002727270404,0x72241f5b007704db,0x1e7d50df77b77b77,0xb72722e7d50df722,0xdb700042b72b2b7d,0x672b70db77db77b7,0xe0400772760f5b00,0x4fb2]) (by decide +kernel)
def n40_d6_7 := decStates xRoots6 wBank 10 48 [0x21e0042e83c010ba,0x74508085d37a0217,0x1f802138bd6f8042,0x2017c000805eb7e,0x64402f000100bc00,0x7880570122015c0,0xa0002f3f1c01f8,0x105e5e0140005e76,0x190bcbc0d82f2f00,0xac1416c0485e570,0x6008282f0020a0be,0x3c298505f0a61413,0x278120a09e08c282,0x5e0861416c3c850,0x74af0009d2f4200a,0x6097a090d05e8124,0xb701c1b474f50d1,0x280e0ca3c7a838e1,0x2d0245629c19158b,0x367ab863e8124b9,0x32f42306cbd01c08,0x365eb8a0d97ae203,0x71cbd7181b2f4120,0xae]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_7 : LevelN true n40_T 6 n40_d6_7 := n40_g6 (decHints n40_P 179 [0x7b7b2bdb00070006,0x22272b7b2b1e7b2b,0xdb43f24db33f227b,0x47c0e7b44db61f22,0x7c33f223b3b7b7b2,0xb7c61f7b7b7c4e7b,0x2441e7bec7b22ec7,0x227b3327b221e32e,0x42827722729b25b2,0x22e72b4db7db72b4,0x40df2b040df2772,0xf44002b140df442b,0x227c2722272b140d,0x272227444227c442,0x7222727005b2b5b4,0xf6b6b7b5b2b5b722,0x6717b717b1121]) (by decide +kernel)
def n40_d6_8 := decStates xRoots6 wBank 10 48 [0x4000d701c22000d7,0x4fa3e0013e3383,0xbd480002f4670,0x5e8144100076a42,0x340a268003b4ce00,0x640005e814380007,0x4003b40a13c003b5,0x6814910007681e27,0xa000ed0480a000e,0x17a1701e001da170,0x32e4880ccb927033,0x22568142895a2686,0x2bd0e1f5c91f40f1,0x45eb940117a04804,0x8bd48c022f52000,0x117a420045eb960,0x22f5cd008bd730,0x38045e8680117a43,0x2e0089d738022745,0x140115a04804568,0x52bc022d489008b5,0x72218045a8d60116,0x2e477008b9490022,0x45c8780117226804,0x7800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_8 : LevelN true n40_T 6 n40_d6_8 := n40_g6 (decHints n40_P 105 [0x22f02f7744c0fd0f,0x203f61f243f2b2b,0x72a220440aaa004a,0x22772a7a77a7cb77,0x1f25b27002777cb7,0x4032f60e2b430dfc,0x22aa44aa00aa0465,0xb23f77430df51faa,0x4fb2b43e0aa27772,6]) (by decide +kernel)
def n40_d6_9 := decStates xRoots6 wBank 10 48 [0x573c022e4a1008b9,0x38e916ee88fae80f,0x14c192f422288b70,0x422832768460c93a,0x289c2bc43064b502,0x53a463f8122991e0,0x222ddd31bc09348,0x10445b88a1116e7e,0x4535cb70488a2dc1,0x3ac3fbaa3fba83f8,0x77601c2ddd7070b7,0x6e928385b8460e16,0x33dd9070b70481c2,0x6930105b85c07810,0x3ddc1bddb1ddda1d,0x378141191e048464,0x527114af4947f774,0x7bc03fbbe3fbbc37,0xf0480923c12024a,0x11e09014578f2049,0x94a0a70480a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_9 : LevelN true n40_T 6 n40_d6_9 := n40_g6 (decHints n40_P 128 [0xb72bbbbbdb0fbfb7,0x7bbdbbb2b2bfbaaf,0xcb4427c441ea1b82,0x250b722722a44422,0x99151ec10f70f272,0x16517b1b81161165,0xdf2b81b16517b1b,0x40df2b2b6b6b416,0x7811e6bbba6b6b2b,0x140df2b2b72b25b5,0x27222b23f2b13f2b,0x2ba2b64f72b27b22,0x25b22]) (by decide +kernel)
def n40_d6_10 := decStates xRoots6 wBank 10 6 [0x5024202b40910ca7,0x4000c67e0129495,0x34120be7847e0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6_10 : LevelN true n40_T 6 n40_d6_10 := n40_g6 (decHints n40_P 23 [0x22b6b2b2b2227c22,0xbdb002b725b2e272,2]) (by decide +kernel)
def n40_d6 : List (List Nat) := (((n40_d6_0 ++ n40_d6_1) ++ (n40_d6_2 ++ (n40_d6_3 ++ n40_d6_4))) ++ ((n40_d6_5 ++ (n40_d6_6 ++ n40_d6_7)) ++ (n40_d6_8 ++ (n40_d6_9 ++ n40_d6_10))))
theorem n40_l6 : LevelN true n40_T 6 n40_d6 := (LevelN_append (LevelN_append (LevelN_append n40_l6_0 n40_l6_1) (LevelN_append n40_l6_2 (LevelN_append n40_l6_3 n40_l6_4))) (LevelN_append (LevelN_append n40_l6_5 (LevelN_append n40_l6_6 n40_l6_7)) (LevelN_append n40_l6_8 (LevelN_append n40_l6_9 n40_l6_10))))
def n40_x6 := toC16 n40_d6
set_option maxHeartbeats 0 in
theorem n40_len6 : 486 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 486) (nx := n40_x6) hs n40_cfg n40_l6 n40_len6 rfl
def n40_d7_0 := decStates xRoots6 wBank 10 48 [0x600ca32f92b4a8af,0x7e5c9465b8085197,0x1ccbd09c732fde21,0x3996e010e65e800,0x7c364b0bd78c7f29,0x2c17c0d0b05ebc83,0x4582f84e160be00c,0x30b05e8002c17a17,0x424b8be4b4582f43,0x14a5fbca3fa5c3f8,0x7294b70d8a52fc00,0x503fbce3fbcc3f90,0x34bf04401034f77,0x695e0a01a5fa5e,0x34ee00c1d034fe06,0x7f0840697c018580,0x403034ee04403034,0x201a5f2600697c04,0x2f034be1380d2f80,0xac0696e9881a5f0,0x70080d2f402034bf,0x3e5d01a5e9740697,0x14c0d2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_0 : LevelN true n40_T 7 n40_d7_0 := n40_g7 (decHints n40_P 769 [0x1e2372df248c2442,0x5b5b4024e055b02a,0x9e1df7b3e05b000,0x407b070a6f00660,0x23322440c62df46e,0x22022080080b110b,0x5a0006d00b1cd24,0xdfa00a4e0aa4022e,0xb07053f006600742,0x9240b62df46e040b,0x2080080b110b2429,0xdfeb1b6f11242202,0x2bc2433412110f42,0x50050b110b824332,0x8bf1427b24223223,0x43111442e1220014,0x44115b5b1122001c,0x44414112200a4911,0x11e21e01e1b6f141,0x2009119b41411141,0x9115b411aa44112,0x2df1414144411220,0x115b1414112200f4,0x1e01e19bf15b3331,0x1141db1115b111e2,0x21e00b110b143331,0xb1331141414111e,0xdd14111e21e00b11,0x6f04a10c6f2b7a30,0xbc0700c62df0440a,0x110be42df0733300,0xf0427001e21e00b,0x300b110b50433004,0x3311140400288203,0x11e21e00b110b143,0x4503010015014141,0x6b1e201450101010,0xb1b1b2bacbeba2e2,0xe2eb0092226b3e22,0xb3b3b225b2b9b5b2,0x31115b33311227b7,0xe21e01e19bf15b33,0x3b0031db1115b111,0xb1e3b5beb9b5b83b,0x22929290e3b5b9b5,0x23b92293e23b244,0x7b6c6f0045b95909,0x7b774540a6f04564,0xa44494919904900,0x3939144914911220,0x1e1b6f143331119,0x909149119111e21e,0xb9009001b442e090,0x111e22e13311e016,0xa004101001e16b,0x564fb6a4004c40,0x1e04400400bb7745,0xb6a4004c4a004103,0x400bb7745005647,0x9922001e13316b40,1]) (by decide +kernel)
def n40_d7_1 := decStates xRoots6 wBank 10 48 [0x70480d27c230349f,0x7a2181a5b8f20693,0x1fc20034bd7a40d2,0x60194c5fbd63fbd4,0x7c89298b7138a62f,0x19a6457bda3fbd83,0x7f32c7f06ccb2f5,0x31ee18802031eef7,0x11c063f4110040,0xc5b8260580c7f0,0x3018fd3600627c4a,0x3e000a0031fa0002,0x130062ec0709c063,0xa00c7e86a0317e,0x60063b414018bf00,0x317a0c00c578000,0x62fc830189f170,0x600c5783a0317e9a,0x62fc000c4063f42,0xc5f8080317c020,0x18be2ec062f8bb,0x500317af780c5f05,0x6c062f448018bd1,0x7800031fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_1 : LevelN true n40_T 7 n40_d7_1 := n40_g7 (decHints n40_P 664 [0x40004409942b4e04,0x409949099042b000,0x9399322001133140,0xe02e133114111994,0x1400102e14111e21,0x14111e21e02e1331,0x1e21e02e13311411,0x1e10b141993e1411,0x41128820b000b0b4,0x50b990b140b990b1,0x74c5b90112882500,0x53f044074f5b10bb,0xf079991e0b62df04,0xe00b110b8c072f1d,0x5049900271e01e21,0x8209900b110b4c04,0x372dfbb2e2040028,0xc1a3e1a1e1aa2242,0x1e1a1128827a2b7a,0x50b41e10b14199,0x40990141120b0b25,0x28821e00b110b0,0x220335033150aa04,0x41e11e0aa1ad0df9,0x111401111b8842e1,0xaf1f93322552bb22,0x145e1ad0f10b49b,0x31e141e11b42b41e,0x30309b00345b199,0xb22a2b2229ba2245,0xb2ea2a7e2aaabbab,0x33222a2a3e22b1b1,0xb240049b1149b114,0x3222ba2a223e3249,0x5010101045090103,0x7bbb9bbb2bb5e214,0x222bb1e22b1b1bbb,0xb4005b0041010900,0x774500564fb6dd45,0x41090004004002b,0x564a6a45b4005b0,0xb22400400bb77450,0x27447744b73c45b3,0xb3d4224db3d22288,0x774a7a45b3b2244d,0x1aa4224222882744,0xa1e1a11220011a3e,0x4a011220042e0400,0xc1a2e1a6e141e040,0x111a1128827a2b7a,0x4e1f00fa9b4a0b]) (by decide +kernel)
def n40_d7_2 := decStates xRoots6 wBank 10 48 [0x2000063b400018bd,0x40317a9a80c5e81,0x1a8062f436018bd0,0x60c80c5e9440317a,0x7c22018b7088062f,0x5f90c0313e4500c5,0xb7070062fc92018,0x313e1180c4f83803,0x627cbc0189f0480,0xc578f40313e170,0x3018b7028062bc09,0x60031769200c5d8d,0x134062ec77018bb7,0x63c00c5d87803176,0x50012dc0f0b4013b,0x58027b14e0096e3,0x4f600c0b004f604c,0x16009ee0201600,0x13d40202c013dc0,0x1100580279804058,0x3004f51340b004f3,0x25b8ea0096e1001,0x4f72a0012dd0c0,0x61080a009ee0980a,0x14013d427014013d,0x340]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_2 : LevelN true n40_T 7 n40_d7_2 := n40_g7 (decHints n40_P 828 [0x33aa3322009339b4,0xa6babbaa9b8aa9ba,0x424432923226babb,0x74f0042a32233e2,0x53f04564a6a35903,0x44304300bb774540,0x44112200349135b4,0xe411131913113143,0x3090300311311bb1,0x2243003001b44000,0x44774a7a3892327b,0x243aa228c2488427,0xf156d9b5509b0aa3,0xd9b516b1e1d0fa21,0xf1119b77cb1e156,0x61cb19bd0f1116bc,0xa1332e1a05549b0b,0x9b5619b4a50549b5,0xe1cb9b4a51b1b554,0xf561570df3e1e1f1,0xf111b881b57d362d,0xfcb3d1570df111e1,0x334bb2e0400e2f54,0x3304bb41e040040,0x133141e140334049,0x3322242442413349,0x55242a2334222492,0x5b4cb23343233222,0xb774b9b76b6b5b22,0xd9b9b229b82272b2,0x22a2b2b6b226bdb3,0x8227a2b77aa7aa7b,0x41e16b22abba22bb,0x14111b42b41e02e1,0xbb41e02e142e1011,0x1e42e144e14111b4,0x1e42e144e14111e2,0x1e02e146e14111e2,0x2e144e14111b47b4,0x44e14111b4bb41e0,0x82e14111e21e02e1,0xbbf8ac4babf2ec22,0x4004520df2bd6f6,0x40480f040666e04,0xc0df5e04040e6f04,0xfb6cc6400066000a,0x80f56565001e6f6f,0xb10ffb0066fb641f,0x4f4550044000446f,0x1e0dc70ffbfb1e48,0x5500559006e0df45,0x10466446664607f4,0x1bfd650df46b00,0x4c054569c0df4eb0,0x6468c0df4551e050,0x610100644664466,0x6040401b07066e06,0x4e04041110046604,0x5511100504604066,0x1e505046040667e0,0x44664066eb45500,0x500556e0dfeb5550,0xf0444664066eb41e,0x14000666e0404017,0x5f0fd1f0680f0b0f,0x40460f2f10c6053,0x46e04094f]) (by decide +kernel)
def n40_d7_3 := decStates xRoots6 wBank 10 48 [0x5004f700c05004f7,0x6e0200a009ec0200,0x14013d400014013,0x27a804028027b800,0x1405004f30080500,0x9ee1e00a009ee4,0x4f3014012dc0f014,0xa009ea1e00a00,0x12dc63014013d82,0x25b9660096e320,0x2004b74dc012dd36,0x27b826080027b89,0x1010004f7084100,0x9ee02020009ec,0x5c02040013d40204,0x80027b9a2080027,0x13d410004b703c,0x38c6080027b04008,0x374e0012dc98004b,0x1fc120025ba72009,0x6130012ec0e04c01,0x7c009fc0216a009f,0x3f4000f8013f4040,0x43b0027e8041f002,0x54012fc76004bf00,0x3f8025b9320097e1,0x12bc00060013bc,0x1360097a0c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_3 : LevelN true n40_T 7 n40_d7_3 := n40_g7 (decHints n40_P 710 [0x2f6ba50df46b010,0x456a0f49b1e01b,0x65523f40050a4f05,0x650df50301e46664,0x42e01e4001b03f6b,0xb00dc31f1e45563f,0x557f0df45655039,0x46664655b4f40030,0x66e0610106006044,0x166046040401b070,0xfcbf064f0df5166,0x666e053330500503,0x4e04111040040440,0xf051110005044066,0x6e0252b2611505a4,0x511100505044066,0x4001e5050440666e,0xb2e500444066559b,0x661e59b4007f0df9,0x2116333060064440,0x7333070074056e02,0x1000670666e08877,0x7f061110042f0611,0xf7056e0788661162,0xdbf0c1fd4f051fc4,0xebf4543f433f00,0x556673f464f40055,0x45fbf437f00a01df,0xf461f41e055b01df,0x7f557f647f55660c,0x2cf05060f1cf066,0x503cf055064e0505,0x5211df055065e05,0x333040045064e050,0x1606006045064e04,0x7070075054e01b61,0x5500775064e08877,0x55ebfdbf50211df0,0xb01dfa01df503cf0,0x33f4001b5db56565,0xa114cf55006637f4,0x11100160c180f0a1,0x677f06111005cf06,0x1e06660001b61b60,0x46fbe4f0187f0006,0x56cf090587f0db75,0x54c040a7f1397f54,0xf4c004c55436cf00,0x54c05b039005407c,0x35083f15b1091050,0x500550504c087f0,0x32f60006b064e05,0xc1b6b7a22bb41df2,0xdb2222b2b21b1b2d,0xadb2222bac41df2b,0xb4e1b6bacbcba52f,0x6b1b750df1b2b1b2,0x3300451df0730e1b,0x7117051df0711100,0xd40df079e0288207,0x2b7000700]) (by decide +kernel)
def n40_d7_4 := decStates xRoots6 wBank 10 48 [0x2004fd0101a004fe,0x25f96e0097a0103,0x4b720c0127c620,0x25f808230027f1b2,0x4b707c012fc4600,0x5780616002778de0,0x4bf4e8012dc2c004,0x6808258027f07a00,0x4b004bf0084b004f,0x27f006070027f0,0x50000e004fd0100e,0x1c009ee0101c009f,0x4f7108012f8080,0x25b92c0096e00062,0x5c0400c013f86900,0x18027e822018027,0x4fd02403004ef008,0x8009fc1000600,0x12fcd6010013f80,0x25f05e0097c270,0x4bf278012fc28,0x25b800088027b8d,0x4ef120012dc800,0x25e8360097e07818,0x7c02000013f41b00,0x5000009de000025,0x20000013f4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_4 : LevelN true n40_T 7 n40_d7_4 := n40_g7 (decHints n40_P 661 [0xc7f454b7f01561df,0x61df07305403b7f0,0x51df071110033008,0x73e02882077117f,0xbc7f0561df030007,0xbadb2b1b1b405056,0xb00221b6b8cfadb2,0x51b950df1b2b1b2,0x1e05064e05050f4f,0x54071df9cf0002c5,0x505a071f093002c0,0xf050a105f1031000,0x6b064e050500512,0xacf25b22b022f060,0xb5b23b3b2dc1b6b7,0x22bbb15f5bdb2222,0xb4b4b7b50fbbdb22,0xf1b2b1b2b4e1b6b7,0x7f050e1b6b1bc50d,0xb10005064e05050d,0x93fe7f001b705a15,0x5b0145093f4c045,0x3f40bcf105b1054c,0x1450ccf095b00501,0xcf04c005400dcf1a,0xdb111004594503c,0xd91df0db33300f7f,0x23b3b209b7b117b,0x9b0850df0db3e,0xf033f02b722f0501,0x6b05063e061f043,0x63e0b4f0a0f09b0,0x5f25f90063f0006b,0x712f005104db7453,0x450135f4c0032f2b,0xa1df9b5b3b2b4db7,0x4c25f1070f1b6b7a,0x50a3f08f0142b705,0x52c005ecf014db74,0x40574f15b110034,0x43330040f041110,0x47b2047b114cf1df,0x40550df043e02,0xf277bc5b73b03b02,0xe7202dffcf72902d,0xb447db7474728823,0xc3108c1df144e72,0xa1a1159c1df105a1,0xf02b7040503d1f05,0x5065e0fbf037f073,0xc0df0eb007f006b0,0xb0600084f41f4e09,0x127cec14001b0006,0xdf1e40df0718fa1a,0xf705a117a115cc1,0x117728f7b7111773,0x288277711738fa71,0x60f2e7e0f7fc72b7,0xd14db74530a3f48f,0xd1dfeb41b705a30d,0x31f2b1b6b7a9b2b0,0x42b7050a008f1]) (by decide +kernel)
def n40_d7_5 := decStates xRoots6 wBank 10 48 [0x71a8012fc36004bf,0x7e0c8025e8320097,0x2fc86004bf210012,0x25f93e0097e1a002,0x49f15c012fca000,0x95e048025785c0,0x4012dc87004b7028,0x70025b9620096e44,0x49004b72bc012dca,0x1040096e358025b9,0x708c012dc9a004b7,0x76360025b8860096,0x2ec4d004bb1dc012,0x25d8f0009761e002,0x7c0018c013f8a100,0x3fbe63fbe43fbe23,0x47f7d87f7d47f7d0,0x597a828fefc0fefb,0x2d2b4004f0bf0013,0x5a5e8081697c4d8,0x52bc0f0202d3bc02,0xae1695e5005]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_5 : LevelN true n40_T 7 n40_d7_5 := n40_g7 (decHints n40_P 1061 [0xf14005a11009c6f1,0xf2405a10110b7d1d,0x4705a22705028d1d,0xf7b723b2772bdb47,0xe78ca7702b029d1d,0xb4db747474728823,0x32df3bd1df144e72,0x6c45f1cd1df10509,0xf6cd32df1b3f105,0x5650df0a358f1051,0x17050bb355f11b70,0x5340df6c62f168f,0x22244042dfa2e46,0x41b2b42b4442b020,0x40041b18f4f40df4,0xf27778f5b723b277,0x142df432df72d72d,0x7fd13f2b778823e7,0xb4e72b2b02f777fd,0x73e1df7b723b2776,0x8823e788fa725d27,0xb2b7703f7fd72b77,0x440a6f04006b4e72,0x40040050600042e0,0x400506044e0453f0,0x1bd6f063e0220440,0x611105e1df060005,0x1004053e01b60611,0x611442df0600611,0x11606004053e01b6,0x1110004053e02206,0xdf06111006e1df06,0x1b61b6066116542,0xdf042e066600053e,0x6044e04433307e1,0x3e02204433304004,0x6b003001e4040604,0x6b4006646b5546b4,0x33008e1df0411100,0x2040c114642df043,0x4006067e0241b,0x46b55009001e41b4,0xf2b411144006646b,0x42dfbb411144ae1d,0x444b1b4244fb1148,0x2e4fb42b42b4422,0x61110098f061110,0x61b6060c116942df,0x61112e06063e01b,0x665f0611100ce1df,0x63e01b61b6060c11,0xde1df061112e060,0x67116b42df061110,0x112e06063e026720,0xdb33300fe1df0db1,0x209bfb11dbc42df0,0xb0fb2e071e021b1b,0x548f10dd1bdb0009,0xbc079990042b70,0xb110b232df07333,0x1e027073e01e21e0,0x7333005c1df07999,0x1e21e00b110b8c0,0x30049991e027073e,0x288201100b110b03,0x10b04333000994e0,0x994e0288201100b1,0x201100b110b03300,0x40f049993e0288,0x203300b110b50433,0xf049992e041e0288,0xb110b5043300db1d,0x4000400288203300,0x143331114999111b,0x41e11e21e00b110b,0x3000990002e14111,0x8821e00b110b0433,0x4001bfc0df041e02,0x39b9b3322003339b,0xfe2804fe21b71003,0x2b9b4b4b9b3e2b0e,0xb462b0045b4fd01e,0xb450056644ae1dff,0x7742bec0e2b8d772,0xffb46a4bb02b0044,0x7bb450056644842d,0x4774bbabf0ebb2b7,0x2882224bac2b81f6,0x88cb4b22bb4b3e28,0x20df223b3b22880b,0x886b4b224ba]) (by decide +kernel)
def n40_d7_6 := decStates xRoots6 wBank 10 48 [0x7000bd2fc112f4bf,0x7e001b45fa7a5e97,0x7e87f7e47f4f8da2,0x4503f85f8aefd97e,0xe11cfc011072f,0x108e5e8082397c0,0x418500af00d3f2f8,0x68080b17c013fa5e,0x3e001412f402058b,0x16e1784a5f008129,0x52f402094bf15825,0x4a4f8a61293e0104,0x949f0482527c230,0x1297a2184a5b8f2,0x7c7f7f87f4206f08,0x18e85f0263a17cf,0x47f8007f000742f4,0x396f018ff010ff00,0xb3f80929caf074a,0xd8098167f000098,0x302cf61041302cfe,0x6e00028059ee0382,0x500b2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_6 : LevelN true n40_T 7 n40_d7_6 := n40_g7 (decHints n40_P 947 [0xb81341cb80515005,0x431b8340cb81143c,0xb110b0409901b80,0x99104033028821e0,0x88250050b110b1a1,0xdf0b12df11a13312,0xb77050bb366b5470,0x56776bc1df0075,0x75d0df5b2b047775,0x2bb22233327775b7,0xbb1121129929b1e1,0xb0075b2525271e12,0x2b74700500567762,0xb74c77725b72bb5b,0x7470050056776a72,0x2772b770074cbb2b,0x1e29922200222999,0xa2a1e275f2a1e23b,0xdf0071e22b1b1b2e,0x77750056776a7430,0x75b77b1e7a772b04,0xb74700500567762b,0x272b001e70077b72,0x70050056776a2525,0x393222772a722b74,0xb71e2a2233222002,0x56776db0075b07,0x32211247772b7775,0x242b007b7b117b23,0x52112224229b22,0x7271e27611623325,0xb2b1ba0071b30222,0x56776a0db7db0072,0x42e72bdbbb777500,0x2275511233323322,0xb001baa2b6b22727,0x24426b1b44200026,0xdb1b1b4400aa2b2b,0x75511331e22bdb2b,0xc110c23322115e2,0x421e1b2e241b001b,0x561162332211222,0xf3b223b2275e2750,0x44dc1e4bdb226d0d,0xb23b23b3e28b8bdb,0x4b24b23b23b23b23,0xb444b2426b2422b2,0x1619911e46b446b4,0x33128821e00b110b,0xb110b133114141,0xe0b01439931e21e,0xac3f4e10b010b101,0xe040f5b080f00c11,0xe5b011004020113,0x11e04ca000400411,0x1aaa004a00040201,0x1100b110b0404401,0x404a0011028820,0x1100b110b0330044,0x40045b0099028820,0x1100b110b040990,0x3007400403302882,0x901e21e00b110b03,0xe81df181df00409,0x6b00066000a8f3e,0xb2e72df21e5b005b,0xb4b7b5b7312df2b5,0xdf7b5b2b5bac75b5,0xb7b5b2b5b6b5b072,0x85f2b3b6061aa6b6,0xdf95f191f06995f1,0x64e09c9c069019d0,0xc002e0df6c009900,0xf0aaa006000c2b06,0x996b0664e0502bb8,0x72f600050]) (by decide +kernel)
def n40_d7_7 := decStates xRoots6 wBank 10 48 [0x502cfe00c1f02cfe,0x5c0183a059ec0183,0xc0b3f8030b00b3,0x66f110018167d000,0x40302cde1b00302,0x59ec04806059dc2,0x700c0b3d87b00c,0x20165f09a018167d,0x2cef1380b2f80,0x165e8660597a050,0x68107f0d00b2f802,0x6e018ea5f0263a97,0x187f8147f01c752,0x5ec0e3f806a117d,0x20af050a82dc1b40,0x296e0cc105e8145,0x4fd00013014fd2cc,0x4e029fa000a002,0x52fc0709c053dc0,0x1fa0006a029fa390,0x50053d40005005,0x30029da0a00a5b80,0x2dc03074053dc000,0x600006029fa0e80a,0x18052f80900c053b,0x1400a5f0080297c1,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_7 : LevelN true n40_T 7 n40_d7_7 := n40_g7 (decHints n40_P 921 [0x5eb82fb5f05fa5f0,0x1df5b55eb5b2b705,0xe5b7b40001e5b38,0xb0e5b15f5b5b2200,0xb5b5bdb5b225b5b2,0xb222b1e5b0e7b3b3,0x72f040fa1dfdddc2,0x7b2e065b002b3b,0x5b005b7b00407b0,0xe05b407b7b005b5b,0x405b5b995b07b045,0x4000e5b043e05b,0x1df5b75b78f5b5b4,0xb1df5b1e3b5b5bca,0xb5b75b7b82f0e5b1,0xe070fc5f0e3b5b75,0x5b5b05b5b7b00993,0xc5f6c6c995e04000,0xb0041e02c02c002b,0x407b0117b2e098f5,0x115b5b05b001100,0x660098f63e0504,0x905001140407b070,0x420115e055b0509,0xdfa40049905b0011,0x8f2ba2d9baa7b652,0xf00a0d22df0002b,0xe22dfa00f22df2,0x9d0df04040bb02b0,0xdf00040d5f0041e0,0x600942df600a0532,0xe0604040bb070006,0xb182dfc3f5050041,0x4b991195fe5f95f4,0x155c8f1e0df5114b,0xb03300510f2e0df1,0x110288209900b110,0xa50e0b5500400600,0x5b5500990b65b0ba,0xb459990692f67b6b,0xb455b7b499022999,0x66000544005b5b55,0x990052e0492f2e0,0x8209900b110b0330,0xb233225b40033028,0x22825b080080b110,0x422209922246e200,0x223b2555b7b222,0x21e00b110b070990,0x1e1000400033001e,0xfa288211ac1a3e17,0x1a1117712dfa812d,0xb61dfe31df0e0f2b,0x2a00a06b000664e0,0xaac7aa4baa7aa7b2,0x2df6bad62dfbba2b,0x777b2246b6bbbaf6,0x884244ac7444ba47,0x2df4428c4448c248,0x5044aa00aa7a4735,0x6a043353330041e0,0x21df5e70dfa5f0df,0x9c0e8fd3fd8f0606,0x17e0df1cd11d3f61,0x70559b83fa2f0130,0x1ea55141dfa9ba2b,0x664e05000aa4000,0xa2ba220a0053306b,0xbbaadba221ea52fa,0xb0dc2b222b3eabba,0x2bee0df06b7b5b5,0xf0033506b0664e05,0xf04c40a02df0de0d,0x2df5b0bbf8fde0d,0x1df7b4b3b5b5b2bb,0x1df02ee0df2b6bba,0xcb1dfec1e05b04b,0x2b07b000ab1df7b0,0x41e0ce0df04040,0xce1df61e05b02c04,0x40402b070006600,0x75b3b3b450041e05,0x4222ac7444b4b477,0x4602df444bc24888,0x72272b09f502df44,0x442b09f44]) (by decide +kernel)
def n40_d7_8 := decStates xRoots6 wBank 10 48 [0x5158052d468014bd,0xa0000a7c8360297,0x14fd08c00014dd2,0x26e8000297a07800,0x2800014ed0480001,0x29ea22800029ea0,0x43c000053e407000,0x686c0297a0100a5e,0x37064052f46a014b,0x17e4500a5b844029,0x52dcbe014b70d005,0xa5f9480296e0e00,0x14af024052bc570,0x7048fe2980a5e814,0x7e0c1fe0b1fe0a1f,0x5e8343217a098c85,0x7f03c642fc00190,0x39663f80e3216e32,0xd1fc941fc1c250b,0xfe000745ec1c3fc,0x50102a2fa101fe0f,0x7e0e054538041517,0x2111]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_8 : LevelN true n40_T 7 n40_d7_8 := n40_g7 (decHints n40_P 1165 [0x19f2011011103e1,0x110d1f0a11a1110,0x2e1018e01010333,0x6126e01101010101,0x2e156e1727216161,0x912dfa288211ac1a,0xf2b1a1115612dfa,0xbb000a0006a0003,0xaa00aa0a00a0004,0xa33a0bb043e0a004,0xf29fa322df0a640a,0x4020331e05a1e0b2,0x43e0a4033aa0a1e0,0x2a1dfa4000aaa004,0xabba9baaa7a88faa,0xbabba7aa7aaa22df,0xa00333e031f39f2,0x39f00335e04000aa,0xd3f494f049f002b,0xa00065fa1e042b40,0x11aa0a1e040bb011,0x660065f60052e040,0x305004040bb07000,0x20111e05a000503,0x3e140330a0004004,0x111544bb41141115,0x75888547b2244433,0x884222ac7444ba47,0xa45352df3e48c248,0x5e151e144aa33aa5,0x6d59f6bcb77cb616,0x1161001d8f33516b,0xe52dfbb01102e10,0x95f11c3f54613311,0xb1b503a6b0162df0,0x1b8851b6661b6557,0xe151e1002bdc336b,0xdf1b1b881b116163,0x2f1335562df1b762,0xe30452e05455161b,0x3a6b0572df0ac11,0xb4b2b7775b225b65,0x8d882b22ac72b2b4,0x2b772df672df2b6b,0x9f2b2be62df6b2b,0x2f2b2bf8f72272b,0xc7aa4baa7777b22a,0xf972dfaabb88a22a,0x227f62df6baaa72d,0x31e003f2b2babba7,0xb994770011333e03,0x88083380b110b555,0x5199154445502200,0x213310b0b61110b1,0x9905414150440288,0x88203300b110b050,0x99050040001102,0x88203300b110b033,0xa09a149b14009902,0x4051e03322330004,0x302233539309b440,0x20b14400aa5a4543,0x50990050a9b1148,0x30288203300b110b,0xe066050050040003,0x333000990052e041,0x820303050b110b05,0xe10500042e033028,0x1b881b116163e151,0x5462df7d862df69f,0xdf551619f0df111,0xb61110b1519915af,0x4a088011133110b0,0x299252b1a11156b4,0x82a080080b110b2a,0xb555b99a1e20022,0x2002088083380b11,0x33242e22babba55,0x95b0022a25524222,0x3380b110b53355b9,0x442bdb200208808,0xb110b00b0b0099,0x7061e03302882033,0x6600de1df63e070,0x66052b77070500,0xb42df6007072e050,0x5bb7707050006600,0x1b71b1e3b5000660,0x1b71b8886664b667,0xb2bcb1e51e6de3b7,0x901e54b2e61e52bc,0x21e00b110b033009,0x9901e]) (by decide +kernel)
def n40_d7_9 := decStates xRoots6 wBank 10 48 [0x78507f84c7f8487f,0x6e040945b8002516,0x1fd44128b750c4a2,0x816e120205bc2a,0x10102f81d040b705,0xd8205e8500817c0,0x102f4370001037c,0x48205e8d40817e01,0x3e040b7088102dc1,0x120815e0e0205b9,0x7000982f40a040af,0x482f8101216f0b0f,0x90b7090770907f0,0x64a8fe0e12a5b80e,0x7cee1be181fe171f,0x5793f0c97e001b04,0x61c1fe1b1fc9f868,0x70088797c1a2125f,0x38133f07f04cb,0x265f010070267f0,0x204cbd008132fc04,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_9 : LevelN true n40_T 7 n40_d7_9 := n40_g7 (decHints n40_P 1136 [0xe00b110b03300990,0x3300991e03301e21,0xe028821e00b110b0,0x10b03300992e0661,0x330288203300b1,0x1b2e143e10112e07,0x12b111b1b2b8883c,0x1010100760001411,0x7072e07886161610,0x8616161010101000,0x5f7070700076e078,0x101df0df7010101f,0x7994008687161610,0x1560b611170b7334,0x66011020b0b25117,0xb06047f6e0506446,0x2e0f4f52e0501b01,0x62e0d7f52e050506,0x62e05b02c0005050,0x4e050502b0700060,0x44b72b2245b23b45,0x2b2b81f772882447,0x7b117b47472b81f4,0x28822b2b7117a11a,0x2df2e0160f72b777,0xbb070006060a063,0x775000660050005,0x7a27c47b224a1631,0xb81f77288244744b,0xeb116b47472b81f2,0x76b611656b9b116b,0xb7b1b64d001e5cb7,0x1b00558851b662b1,0x1b61162b111b7b11,0x54554d6551b881b5,0xb4b72b226b5b225b,0x2b778d286b2b6b76,0xb76b72b6b2b81f2b,0x6b4b7a22a7b227b6,0x81f77bb28bb2b6b7,0x22df006b76b72b,0x32b89f79f0042033,0xb110b03300990403,0x4000330288203300,0x50405551e02b4400,0xe67e045455665040,0xe60efe01b7741e01,0xb110b03300992e01,0x6fe02882052e050,0x5005051e65005,0x601df0047471b005,0xc46406f6901df004,0xc4f061e055001b4d,0x4f060406b02b01b0,0x7f60406b02b01b0d,0x6b441b6b6461b65,0x1df066e051e0661e,0xb501df0401df00c0,0x69f7b117b051b001,0xb599f6116f02df11,0x6e2f311df551b881,0x5b995b5599f5554d,0x5006b10b110ba33a,0x56b59b6b55088011,0x80b110b233229925,0x2992551e20220800,0x2080080b110b2332,0xb1e01e65e0552202,0x21e01e60efe07471,0x552bb22bb3322333,0x5a0a322bb222bb2,0x2b2ea7e28a2222b7,0xa1991222b1b1baaa,0x1288250050b110b1,0x10b151991a11a133,0x8211133110b0b011,0x611a11106b44a28,0x5c8f0d02df195f15,0x65bac1df005b666b,0x75b55605e1df05b5,0x11df5bb3f045b7b7,0xb00b67b11665b65,0xb11931df102e10b1,0x1a1336061990b010,0x11a111999b11cb1e,0xb50b6a10a111aaa1,0x9c1df005b60b50,0x775b5605e1df05b5,0x65b0baab3f445b7b,0xaa1852df167b990b,0xdfa660b14ca9aa00,0x77bb500500afb732,0x64cad32df44fbbb,0x6fb6fb6660]) (by decide +kernel)
def n40_d7_10 := decStates xRoots6 wBank 10 48 [0x304cbf01c0804cf7,0x100997c090265f84,0xacb633c7f4287f1,0x23fa023f8563f044,0x7c7f8787f4087f87,0x14405e88aa297f0,0x402084bd010212f8,0x18425f80e040427b,0x378847f048212fc2,0x4443f9683f8445a1,0x2fc23140bf40c7f,0x712167118fe090a,0x8662f404198be1,0x60884e7b8081397c,0x1cbf01c0009cdf01,0x1397e0104e5e8041,0x272fc4509cbf288,0x144a5fa8c1397e09,0x8130f70004c2ec1,0x987981026176038,0x898bf1c87f01c08,0x44e3f80]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_10 : LevelN true n40_T 7 n40_d7_10 := n40_g7 (decHints n40_P 1030 [0x5b96b141c4f92f54,0x95b062df14119f01,0x90b0b10182df2e16,0x90b41f0a1a11a019,0x50b990b13310b9,0xad0df1e133128825,0xa33a0b699960bcb1,0x1288251150b990b,0xf6f6fc1e6fc4cf10,0xb1611116f11ec6fb,0x11dfec4b774b6614,0x4b2e1515d11dfece,0xe51151c0f1c2f171,0x161664b16555a9f4,0x6b9f115b74b74b16,0x775b5551116614b1,0xf11df5b021df5b7b,0x11df1714b15151e1,0x664b161515121f1c,0x4b555a9f3e516161,0x9190b0bf80df74b7,0xb0b09910b13310b,0xe16b446b28821331,0xb995bb0f02b11102,0x6b10b110ba33a5,0x4d9b6b1e52882115,0x3300b990b556b56,0x15288210010b990b,0x99151f02b2b1e051,0x8250050b110b10c1,0x171991a11a133128,0x3311e250050b110b,0xdf6f52df0211a111,0x56a6620f00a1b272,0xbb77a5560442df0a,0xc5b6bb66a645f04a,0x72b500500665bfbe,0x66fbcd1df44fb2b7,0x50b620f00a6fb600,0x442df0a50060b50b,0xb45f44abb77a560,0xb141d4f546bb0b6a,0xecf0f141e52df036,0xb633360b5b995b61,0x1288251150b330b0,0x51e16fbf0f666100,0x9f6bcb77cb6165e1,0x221df2e15516b6d5,0x10b151991615c9f1,0x8211133110b0b611,0x11a1115116b00a28,0xba33a5b995b5c9f6,0x882115006b10b110,0xb0990556b564d552,0x210010b330b0b330,0x1f02b2b005115288,0xc4110b0c40c141c,0x199110b51ec0c141,0xb000b0b110b1331,0xe10c119b13312882,0x1b441b5e012fe107,0x5677002b77b75b,0x7672b77b7472b665,0x7bb7a700bb2b71e6,0x7bb747bb66500567,0xb02c5bbb71e6767a,0xfb5648c1df00fb5,0x62b772b55606e1df,0x65066466fb666fb6,0xa0c301ad3fd9f0,0xdfa20f00fb0b150a,0x542df0fb564a0832,0x66fb66bb77bb5560,0xa063011e6466fb6,0xf6301c52df0152df,0x1ec0c59f010b170d,0x1ec0b59f06500b16,0x2d1b1e014be141fb,0x1111b1b2b2b4b2b,0x1df640c54141112b,0x1010106660614140,0xc4061e046460610,0x1df06501df044e06,0x33119919811df171,0x33110b0bcd1110b1,0xf110b000b2882111,0xe8f41cb11cd1621d,0x133115b2b7a30f2f,0x39931e21e00b110b,0x15b]) (by decide +kernel)
def n40_d7_11 := decStates xRoots6 wBank 10 48 [0x32f6291fc848a0bf,0x6a5f0126d95e0f9b,0x3b4000503e3f4042,0x20207c5f0000c07c,0x83e2f40a0003e3b,0x10ec5e8043b17e0,0x4fd050352fc761fc,0x70301a95e0007e1a,0x38353f03d0d4b,0x61a97c0706a5f0,0xd4fd0000c0d4fd,0x323f8141a95e1800,0x2f80051cbd8a87f2,0x62e97b158fe018fe,0x645d2f428174be07,0xcc585e8122e95e0,0xfd8b47f0d92f2fc,0x300a1de0007e0a,0x3d050bf060142bc0,0x287b800070287e8,0x43f403050bf00031,0x4000287e8000602,0x143bc00050bf0,0x7e860000287e814,0xe00005]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_11 : LevelN true n40_T 7 n40_d7_11 := n40_g7 (decHints n40_P 781 [0xb050932df3f91df1,0x21e00b110b133115,0x91df9b115b39931e,0x1df0111590df3e10,0xb1e2e9f226b111d7,0x72df2b22ac7224b7,0x52df7b2952df722b,0xb1e05b025b226b2a,0x1df0006600ee1df7,0x1e1df70050007e,0xbd1df040ad1df7b,0xaf3941df0f9f05b0,0xb9b2e21af1341df0,0x2cb9b1e29b229b22,0x607b0005b0055002,0x7b071e07e1df000,0xa7f05b00bd1df04,0xbbbbb9be3f9b9baa,0xf0001e2bbbb229b9,0xbb072e060fb0b32d,0x5933099a932df040,0xfb6004ca4ca0a500,0x400bb77bb50056fb,0xa0a2f4c00a932df,0x300b110b504c9900,0xa2f1e03003288203,0x6f383f5b15090100,0xa2e2a1e27b331df2,0x7e22b1b1b2bacbeb,0x1e133111ea91126b,0x99111aa1e133bbbb,0x1a11332211a991a9,0x22001c4a99911a11,0x15b5ba5b5ba5b991,0xa431df32af7b3c21,0x7b2b777b7b7a22aa,0xbbaa6b3b22bb8227,0xf999007b7b6b7bbb,0xb110b504c9900090,0x3e03003288203300,0xb110b233225b097f,0xe23322825b350050,0xe123c224233003c6,0xe04020991e055b01,0x15b5b05b001105b1,0xb110b09900532f01,0x61e0990288209900,0xb102e19b15005b00,0x27272225b23b2006,0x2df22702df43e27,0x7243e2771e273af4,0x252df242e27272,0xa1df2223b1e2727,0x9b22728272727222,0x22752df6b22872df,0x23e7477b22771e27,0x77a77252df742288,0x311991a05a10777c,0x931e21e00b110b13,0x36f3651df0119b39,0xb2aaa7a21b7441df,0xf222ba2b222b22b2,0xaaacbcba52fac31d,0x2ba2ba3e2b21b1b2,0x2b7054afa06b6baa,0x10032b7a0501a0a1,0xf2b7054af014c5b9,0xf7a53072622df072,0x2ba2b705a30ac31d,0x2b705aa2b2ba7a9b,0xfd31df46f022df3a,0x79]) (by decide +kernel)
def n40_d7_12 := decStates xRoots6 wBank 10 48 [0x70022e2f40a050af,0x7e5f0011817f178f,0x3b40a0003f3b4040,0x20107e5e83c0007e,0x7c190fcad0d83f2f,0x198fe014645ec623,0xe060ed0f4182be,0x2030758060c15e00,0x182bc8b060af0023,0x1d60f0000c1de000,0x183b54800018,0x3057870000307686,0x26cbd028182bc080,0x6308fe000c25f810,0x68bd5247f001492f,0x5f006070347e03e0,0xbe1381a2f404068,0x517a6e0345e8500d,0x1a2bc19068bd0081,0x345e8240d17a048,0x6458bd105152f42e,0x2e17a0416e5e8b,0x2fc008d4bf1707d0,0xc4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_12 : LevelN true n40_T 7 n40_d7_12 := n40_g7 (decHints n40_P 1254 [0xe788fa722777b227,0x7b8f76b72b278823,0xaf6b2e72b2b777a7,0xb0011332200339b2,0x10b23322992339b9,0x22332322350050b1,0x82df8d002b712,0xfe1dffb1e0f7f5b,0xe07db0402b2e0660,0xf3c0ebb2bdb0db71,0xabb422df1ebbc91d,0xbb4b727b2bbbb9ba,0xe9b29b1e27bb2b77,0x4c0004e2770e3c4,0x2dffb0070d91df00,0x7db040a2e06600c4,0x19bf1e1bbdb33887,0x21119b14211011bb,0x888c223b2223c332,0x22b28ca4b21e4b28,0x3b23b23b9b29b22b,0x23b23b23b23b23b2,0x2ba227ca7ca2b2ea,0xbdb2b9b9ba4ba4ba,0x10b133119b999112,0x19b39931e21e00b1,0xf2bbb04c0bbbb2eb,0xd42dffbbb677b91d,0xb440aa500566bbbb,0xb2b227a7a772bbbd,0xf7f0db99900bbdbb,0x300b110b50db3300,0xdb70073003288203,0xa2a223ba21bdb000,0xe2a4e22b1b1b2ea2,0xba22a222a22a22a4,0x6b5e23b3b1e2aa29,0xb1b1b6ba6bcba2e2,0xca2a226b222b2e22,0x1b1ba2aa21ea5e2a,0x2dfabb2a22a2222b,0xa2b4ea22b2aabbd6,0xa7e28a26b6ba2b6b,0x22a2222b1b1b2ea2,0xa222e41df2d9b82a,0xba2228c224bbb1e2,0xbbcbbb2bb4e22d22,0x22bb222b1b1bbbcb,0xe29b22bcb2bb22bb,0x2a2229b2b2bcb9b3,0x22d41df3e26b29b2,0xb2a41df26b22cb6b,0x26b1b21b21b1b2a2,0xb6b6bacba2a2a22b,0x4b22286e21b6b2e1,0x82a2722b2ac7224b,0x3e28cbb2bb4e26b2,0xb2b1bbbbbacba2bb,0x1011e03031e01e21,0x2278887207001717,0xf213412b7071e0,0x1b1f1991acb3c1bb,0x50bbb1e10b13313,0x311320ba0b22cb50,0x11551dfcb129f6e1,0x3c15af1115af00f1,0x902b3c2340cb3ccb,0xb1e00b110b033009,0x3c003003283c8222,0xc71df04e19b1002b,0x93931133220011a1,0x111201343131c111,0x11226af29b1114,0x60fb0005b02c0,0xd02b07050008e1df,0x141e02b000851dfd,0x1201332200149b4e,0x2724b2225b23b241,0x2002df722802df42,0x24227c2a30df3c2e,0x2729b22b2b27c42e,0xb042e01e30022a2e,0x5000642df00060f,0x3e022331e0a0bb07,0x422724b242e22b2b,0x2e2112df722552df,0x2cb1e2327c30022a,0x2e9f2223b2e22b2b,0x2c72df2b22724b22,0x26b27c282212df72,0xe27c2b227c226af2,0x54040002b6b6b1,0x22b4331e0a51df40,0x27af428424222002,0x22332200442cb2,0x1d51df4000404c40,0x2101000141f0f010,0x51df708c74e02b24,0xe01717270710101e,0x1710100303003e23,0xbeb071e028820717,0x1eb16b1e32200339,0x1df006b180df116b,0xb361df261df6b2d3,0xe21df33a41df26b6,0x1df9b11180df9b11,0x1e328af9b29b00b3,0x1416b121210101e1,0x16b1cb12101180df,0x6b242040402b0214,0x6b433a30cb2d430b,0x49f2b761df0]) (by decide +kernel)
def n40_d7_13 := decStates xRoots6 wBank 10 48 [0x78dc7f8d87f1887f,0x7a041064f8004193,0x364bf002392be381,0x2317e01c745f86e,0x7c461fc04118be01,0x5e8580f95e0e83e5,0x30381f3f03d07c,0x183e7e8061d83e7f,0x1f2f41107cbd0440,0xde5e8120f95e000,0x7139342fe3b1fc00,0x580e95e018580e9d,0x381d3f83d074bf0,0x27f0061d83a7f006,0x4403074f70100307,0xe97e048060e9de0,0x23c1fc09074af000,0x707a1615e0247a5f,0x3e0b0eb00c0e0b0e,0x58759181615e01c,0x42bc000b0af8fc03,0x365f0248d17c0405,0x104af0ba402f85e4,0x1e9705f807]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_13 : LevelN true n40_T 7 n40_d7_13 := n40_g7 (decHints n40_P 979 [0x10b50c7f33000990,0x3288206b333000b1,0xdf4002b94f7e0300,0x229922b2b06b0250,0x22350050b110b233,0x385b995b2b6b3e23,0x6b3331b50b110b83,0x23932aa1b1b38835,0x222a22ba2a22a332,0xaa6b001b2000222a,0xe301100110221b6b,0x101010101e15e01,0x161616121010101,0x62abe28a2272725e,0xa22a22251b1b56aa,0xa50053bb75b90612,0xfbfb65b5b005b5b0,0x2c4002b772b50056,0xdf511df9af05b05b,0x99000a5f5d0df471,0x209900b110b0a50a,0x5fbb0a2e09009288,0x56fa105f5030100a,0xbb7bbb9bbb25b5e2,0xb2bb2bb7e22b1b1b,0xaaaafaaa5ba9112b,0xf7b5b3e199119911,0x33d3d3b2115b5bf3,0xe05bbbbaf56f00a0,0xa110a1e0a000a1,0x12200a39319b412f,0x1aa4af1ea5baaa33,0x70e5b3b29b25b9b1,0x9b82272b2b774b9b,0xb5bf3f9b5b3b9b22,0x7b9b9b3d3d82f3d9,0x6b6b9b3d9bbaf7b,0x61e0402033005a00,0x99022f011aa0a006,0x88203300b110b050,0x500a00060003302,0xe5b75b21b5b055b1,0x1df222b5b23b3b20,0xb7bbb22bb15f5b08,0xb21b1b25b5b7b4b4,0xe2b5b2b5b7b7b2b2,0xb7055b06b6b7b7b0,0x90723bcaf5b05b12,0x5105b081df75b5,0xb75b3b2b5b2b756f,0x51a31009dd5b2b5,0xf5b72277de0df2b7,0x8823e71a1df22778,0x5b77fdcaf3b72b27,0x9916b2e7ee0df1e7,0xe21e00b110b13311,0x7719b11010193391,0xf1df7b7b67b002b,0x405b5b5005667b7b,0xb7b2b2275b75b7b4,0x2a52df5b22b7b2b7,0xb7b5b7b5b25b25b2,0xe23b3b2e22b1b1b5,0xb1e25b225b1e25b2,0x7b27b229b225b7b5,0x2e27b7b21e7b224b,0xb227b2e22b1b1b7b,0xb7b7b072df5b7b27,0xb7b5b7b5bbb220e5,0x26b6b5b2b6b5b2b5,0x27b7b2e2bc224b7b,0x1b1b2e7b2e27b27b,0x27b227b227b1e22b,0xbe25dbb221e7b27b,0xb1bbb7bbb4bbb2bb,0xb1b2bb22bb2222b1,0x2bb25b25b1b21b21,0xe1b6b6b7b4b7b2bb,0x4040f42e01b6b2,0x141a81df01014c40,0x3b23b22b4101000,0x101daf7000bc72e,0x3e23e0171727071,0x13b42224222bc420,0x44141b70df27c212,0x283b2e2121220404,0x1b565b7b62e25b5e,0xaf025b225b2e251b,0x2b705a]) (by decide +kernel)
def n40_d7_14 := decStates xRoots6 wBank 10 48 [0x7000b82fc032e0bf,0x5e019ba5787a6e95,0x10c7f90877000dd2,0x60487a57a941e95f,0x78bf0f4bd0283d2b,0x3f8042597a020965,0xee00003038fc12c,0x7806071f80480607,0x4e038be0100e2f8b,0x1c5e8140001c768,0x1038ae0d00e2f802,0x4a597c019a65f01,0x2f403108be52c7f1,0x45f0002117800084,0xb62fe441fc0810,0x5f8066a17c5b0fe0,0x6451fcd51fc03354,0x616e0491857c8c3f,0x313bc07230b71ec8,0xfe0192c5f014000,0x12f6491fe481fe47,0x1250fe000d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_14 : LevelN true n40_T 7 n40_d7_14 := n40_g7 (decHints n40_P 1165 [0x2b705aaf05b91003,0xa2a2b705a310095b,0x2b1b1b2ea2a2a228,0xba2e25b5e283b1e2,0xb2e22b1b1b5ba5b7,0xa2abe28a2225b225,0x2a22a2222b1b1b2e,0xe15e01e102e102e1,0x10b233225b1e212f,0x22992122150050b1,0x2b77aa7aa5ba25b2,0x5b7b79b0e5b2e27a,0xeb9b5b2e275b2b77,0x7aa7ba5b6b7b5b5b,0x5bbba2e27a2b77aa,0x25b0011091df15b1,0x65b7b671f5b001e1,0xb0045b7b775b5005,0x5b5b7b5b7b5b005,0x6004ca851df291df,0x4abb77a50056aa,0x91dfbb4ca4c0a4c0,0xb110b0a0a0a4c1,0xa2e010012882011,0x1c93439b30a05b5b,0x3391441dbdb44949,0x9b9b891df3c9b119,0xf5b25b00119b9b11,0xb1df3b3b25b5bea,0x5b5b25b9b23b3b5b,0xb5b7b5bf3f9b5b22,0xb9b1e2caf5b2b5b7,0x991125b15b1e1339,0xe05b06000353035b,0x5b3300405b0705b2,0x49190dcf993b3b11,0x1a99114111201119,0x2a3ba29ba1a99221,0xa22aeb2bbaa522df,0x1e29b9bbbbbaa2a,0xa2e0a060959094c0,0xbb0a09a09040a070,0x339bc3f2e1330bcf,0x13b3b114b19919b1,0xb25b25b25b3b3b21,0xb25b3b23b23b3b25,0x3b22b22b24b27b25,0xf29b2891df9b23b2,0x7b1e3b4b7b2b7b6a,0x3f2b9b1e3b9b7b4b,0x9939993223b3b2b1,0xb115b33119911201,0x133115b1122e9f25,0xe11e23b25b21e02e,0x115b19b15b111202,0x25b21e00b110b133,0x1315b11202e11e28,0x3114111201993413,0x2223b23b21e02e13,0x1120126f13319b11,0x10102e1331df1bb4,0xb3323c1db19b1212,0x1210102e12d0df1b,0x80df11bb1db19b12,0xc91dfbb236f00bb7,0x101780df3338c2bb,0x2b021db19b1cb12,0x10109b23c20db09b,0x9b17b17b09b3030,0x115b09b1e023b3b2,0x1e00b110b15b3331,0x3a9001111e2825b2,0x330052b7b1af5b0,0x1288209900b110b,0x31305b7000600010,0x5b3311411121e934,0x11220a1df25b0011,0x1a1dfa01095b3001,0xb110b0509904cbb,0xa1e0100128820330,0xb110b133119910,0x233225b00111e21e,0x2203b003b0b110b,0x79b2275b725b2992,0x6b1e79b5b6b71b5e,0x81df05b0c0c00047,0x565000550005b5be,0x72b70500d7f05005,0x22e09990272ba9ba,0x6b0000e5b1e09900,0x21e00b110b033007,0x33004023e01e2827,0x205b333000b110b0,0x46b4e0225b8885b,0x8203300b110b0990,0x9b009b2e033028,0x1df000400233a2f0,0x463f0112b2a1df14,0xb21e00b110b13311,0x1111e2825]) (by decide +kernel)
def n40_d7_15 := decStates xRoots6 wBank 10 48 [0x6000812f403204be,0x18767f0092597,0x1383b2f8040ecbe0,0x4020065f0041d97a,0x3c9d00cbf0bc032f,0x2b0065b812088067,0xc00cfd25c032f4,0x10065e8040197e00,0x5200cb714c0327c0,0x460193f26006579,0x11ec033be4d00caf,0x3c0197e090065f81,0x1e8032fc2e00cbf1,0x63c8064f8240193e,0x20032dc07024033b,0x100065e8860196e9,0x4800cbe4a4032f4,0x710e0197c1b0065f,0x3e104032f87000cb,0x4c3fc9c3f9bc019,0x62f8261f812098bf,0x3c2917e290fe0904,0x5e148be1487e1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_15 : LevelN true n40_T 7 n40_d7_15 := n40_g7 (decHints n40_P 1133 [0x3141112019934313,0xb1122faf25b00113,0xf14112012af13319,0x1df19b210111431d,0x7b62b005b773323a,0xb045b7b5b500565b,0xb3c7b7b225b775bd,0xb7858585b23bdb23,0x500565b7b62b005,0xb995b885bdb445b0,0x2411001e285b27b7,0xba77112bb992225b,0x50056bbfb6abbb,0xbb4cdb0770db44bb,0x5f005b00bb20fbb,0xf75b5b500565b7b6,0x5f5b0015f7b5b778,0x1331140045b2299a,0x11e2eaf25b21e02e,0xf019b14111201991,0x5b2b79095b2bb02d,0x6b5b3b272bbaf2b7,0x71df16b333111e01,0x1e2212df26b21e1c,0x40116b1112110111,0x5b2e00c5b7b0c2e0,0xb312df7b5b1ba8f0,0x40005b3e01b1b5b5,0xbdb23c2122df6b00,0xbb432dfa00a03013,0xdfa440004cbcf95b,0xb50056fbfb600a32,0xacf7142df7aa1dfb,0x444c191df0050fbb,0x9a1df04404cdb,0x11939396b33116b,0xb191122752df26b0,0x3331115b01120196,0xb21e11e0d71df15b,0x1202e11e2952df25,0x23b2133115b15b11,0x1121e11e01e11e28,0x9096b3e0415b110,0xe06b6be62df2b6b9,0xc2e046b002b94091,0x2823b21e00c5b7b0,0x75b5b0400023e01e,0x1b672df5b3b5b1b,0x1df95b0274c095b4,0x229d3b95b227c18a,0x2df2bba1df2e0449,0x90bf02b3e02b2b77,0x11331409a1df909,0x202e122872df29b0,0xffd1b6b6b1194191,0x1331144b7b5b3bc5,0xe2b72df25b21e02e,0x3311414111202e11,0x2c72df26b21e02e1,0x101114111202e11e,0x9b21e02e13311400,0x11202e11e2d72df2,0x1e02e13311411141,0x2e11e2e72df25b2,0x11b5f0a5f0141112,0x112bca1df381df0,0xf04002b004002990,0x220044111e9b9984,0xb99eb0449bdb4499,0xdf111990244e02be,0x14991e120b1df681,0xdb1b1df41121011,0x44ea1df4da1df2e,0xc15c1129b0022990,0x1412011991911415,0x21e00b110b133114,0x2011193391e2825b,0x110b03300419b411,0xe09009288201100b,0xb05b05b2e05b05b1,0xbf90002b1df0405,0xdf005b03b1df0404,0xf005b7b5b7b5bf61,0x45b7b5b7b5b481d,0xf07b02b2e0ec07b0,0x51df0407b1df5b1d,0xbec442e7bec007ba,0xf7b442b040407b02,0xdf4446b1df90000b,0x1df40409b1df48b1,0xb4040400ec447ba5,0xb033007007b442bd,0x222825b21e00b110,0x22e05b071e09009,0x7092727b0405b02,0x7b7571df005b01bf,0x273c1df72700775b,0xe0d50df070045bbc,0x70400c1df02022,0xf747bc274c1df727,0x727207070702d50d,0xdf71c1df00900bc7,0x5e7e51df70702c1,0x72722207070]) (by decide +kernel)
def n40_d7_16 := decStates xRoots6 wBank 10 48 [0x5008042fc00010bf,0x7c100085e8040217,0x2f800010be030042,0x5f0040217801008,0x10be358042f82001,0x217c3e0085f22e0,0x4042f85f010be0c0,0x40085f1520217c6f,0xf010be1b4042f91,0x17c020fc220085f0,0x42f838010be10404,0x85f00e0217c1b80,0x13c7f080042f01e0,0x63f8002717b280ff,0xbf1007f2ec7e2e,0x170805f0803f05c2,0xbcbc0002f2f4,0x783c1797c0405e5f,0x282f87a530bf5307,0x505f0001417c088,0xa0be0c0282f808,0x38505f07]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_16 : LevelN true n40_T 7 n40_d7_16 := n40_g7 (decHints n40_P 1528 [0xfdcf05b05b3a9001,0xba004c93002b7ba7,0x54c6cf4cccf05b05,0xbb50051e6004c4c5,0xcf4c93f0044cbb77,0xf4c77db1e51e64c7,0x16033005004c4435,0xe010012772011061,0x25f0702b2e06061,0x2b8d2b5b8d5b0004,0x2b00500562bfb677,0xec2bdb077077db44,0xf9f291df002c5b2b,0xdf2b50056fbfb644,0xbb41df73e1df70d1,0x40dbdb4400c41df2,0xecf93f002c5b0004,0x51e655071dfe4f,0x51e6004dd2b772b5,0xb7f44a3fdb77db1e,0x64ce4f4d1df93f00,0x4435fdb77db1e51e,0x3fdb77db1e51e64c,0xb7e55e61e5b7f44a,0x5b9cf00e7f747d,0x2b0a4f3e0606002c,0x500060604008f070,0x5b040dd0702b1e0,0xb2e0fb0600071f00,0x669af7b0402c0702,0xfb07bfb6116665b,0x777b5005fb6665b6,0x60ec005b0447b7b,0x4058f0702b4e061e,0x6006043e02c005b0,0xb2c5b04040702b00,0x52b6fb602b02b05,0x70775b7447774405,0x505054e650702b2b,0x705b7b7477072b1e,0x505553e6070db7b,0x471df7b7402b4755,0x708d78d77b7775b,0xc8d7770505777676,0x61e0707b005b0472,0x4055f2b7071e0700,0xfb67b775b77b7b60,0x707028f7cc1df7ec,0x66fb67672e6051df,0xfec76642f7050565,0xe07b005b7b774768,0x4051e0506006661,0x50051e671f005b04,0xe06060045b7b775b,0x65005040dd0702b2,0xb7472b050505055e,0x3d1df42d1df1e045,0xfb646d51df4040,0xf05b007472b0505,0x40d81df0c81df004,0x7002b1e0fb0061e0,0x407d1dfec045b04,0x67472b0505464666,0x55e02c005b00056,0xb1e0505cf0600606,0x7bc75b7b7057002,0x1df78d1dfdb7227b,0x67677f51df70709d,0xe7f741e74705057,0xb772b50051e62bf0,0xf0050060600425f2,0x504008f0702b0a4,0x72b050505055e650,0xe00b110b13311474,0x4112011193391e21,0x21e00b110b133114,0x201119339222825b,0x332200334419b411,0x9b9b44bbbb449b9b,0x900b110b09900511,0x6061e09009288209,0xa0405b0705b2e0,0x5bbb775b50051e6a,0x40a070a2e0606004,0x50505055e650050,0xb110b233224747bb,0x229122825b150050,0xe2425b25b25b1e29,0xc27b23f1df2425b2,0xdf225b27b242927,0xdf445b7b5b7b5be8,0xbc25b7f1df7b2f71,0x2422b2ec27b2245b,0xf2425f1df4f1df2e,0x7b04f7b2ec447b7a,0xe427b42ec447bbc2,0xc7c922bc7c7b2421,0x42423bf47c4447cb,0x3e4ec447bbc7c7af,0x1eb133227b24222,0x10102e1eb19b4112,0x9b332eb1419b1212,0x21210102e1f21df1,0xb480df119b1419b1,0xf1dfaf1df246f009,0x80df333d41df29bb,0x21419b1cb121014,0x10109b242040402b,0xb42041417b043030,0x121bc4222041e027,0x323ef1df42242212,0x2204041417b27b32,0x110b233224224242,0x22825b03b003b0b,0x929d422242229229,0xe7472b73b5b3b742,0x27722b7472882221,0xb0e3c223b5b72b77,0x3c2744774b4b744e,0xc4422bc2e41df888,0x72b2b2d3c24423c3,0xe72b42427eb7243b,0xb225b77474728825,0x4b227241e27227c3,0x5b27c24242e2427c,0xc1e2423b23b22bc2,0x1e24227444b22727,0x3b5b2b9d4730df24,0xbf2422b42b42b3b2,0xb44b74ac472b9d44,0x84828bc424447474,0x77]) (by decide +kernel)
def n40_d7_17 := decStates xRoots6 wBank 10 48 [0x79487f9447f2747f,0x4f17b2a0ff298f,0x2f6551fc07278bf0,0x3417f2b0fe0018e,0x3c1b474bd95c7f02,0x5b88a4596e051165,0x4bd0651e2f40722c,0x97e0c8225e83608,0x112fc57044bf0d01,0x22578120895e600,0x2f4070dc113dc0a,0x2c5b86e4017e0010,0x1fe591fe581fc1e1,0x20529a5792e3ecb4,0x2800030ed00a5b2f,0x617a07800061da0,0xc3bc36030bd008,0x60fe001b85e81e04,0x3d000c82f65d1fe5,0xfe0da9e5e800a71,0x6cbf0001b2f54f,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_17 : LevelN true n40_T 7 n40_d7_17 := n40_g7 (decHints n40_P 1119 [0x33e090940f4b1df0,0x288203300b110b03,0xbc700a02df009009,0x110b0330022e0909,0x900922282721e00b,0x330009090002707,0x8206b333000b110b,0xb133191916b2e028,0x193391e21e00b110,0x112011199b191911,0x21e00b110b13319b,0x9b1e19339222829b,0x1120113932e129b1,0xa111cbbb1ea1e133,0xc91911a1a103605,0xb000b0b0c1e10b1,0xc11a11220c8880c2,0x1411123311144e10,0xa111cbbbaaa55a1e,0x99910b1a1190b90b,0x122a888a250050ba,0x2a11415a1a11aa11,0x50050b110b2a929,0x4e171e12a2332022,0x7a12df7cb2788872,0x77e02df1711d61df,0xe76b71b5e7a727b2,0xa0c0c040076baa1,0x505005000aab61df,0x270500f4f0500556,0xc27888723e74727b,0x2df77a1e7a2b2478,0x2788724e106e1701,0x772b10112b72b7cb,0x221e7408080727b2,0xa2b7478c278872,0x5931df172b77a77,0x7050565005055005,0x1e72b7772b2b25b2,0x27726b72b7788722,0x7221e7a727b2772b,0xb7727726b72b7788,0x30020003933e0572,0x1366b000aaa1e03,0x12121002df72220a,0x12df722205052772,0x7222161627323231,0xb110b0790902272,0xe021e01e282721e0,0xb110b04009091,0x1e022a888a20a999,0xba00090906b0400a,0x8209900b110b0409,0xeb0400a00099028,0xe06b440c1e1b16fe,0x4e21b441b0ac0df5,0xb275fbb2722b272a,0x56aa67702b0a2a6,0xba0f32df4aabba50,0xcaaa22a77a778cfd,0xabbaa722df8a8a83,0x8a83e11e2aab22df,0xc22dfa1aa14f128a,0x551df1a1e1ac1aaa,0xa02b0a111a111a11,0x50056aa6785858,0x78cfdba4042df4aa,0xa22db22aa33a88a7,0x3222a77241100228,0xa1a07962df27c113,0x7a3323300839329b,0xb2332929222a88a7,0x992322350050b110,0xb873332b895b95b2,0x2388350050b110,0xb7c2bdb771b2b772,0xa44a1e3848a82ba1,0x28a2e200a88a5566,0x222a1e7224233002,0x88a27a2b72e1a7e1,0x11a111aa111cb2a8,0x50b110b1a11919,0x1aa11122a0e0ba25,0xe14113301148e1a1,0x11cb2a88a27a2b72,0x1a171415]) (by decide +kernel)
def n40_d7_18 := decStates xRoots6 wBank 10 48 [0x701c1b2f40806cbd,0x585e8112f97f2f0f,0xbd008002f4002,0x5f8140c80076832,0xbf2c0002fc9c00,0x16e110005faa00,0x4002fc8a000bf088,0x579ae0016e6b,0x12000bf2180027e6,0x4c20017e5f0005f9,0x7070002dc1c000bf,0x5e708005f9c00017,0x3bc230009f988002,0x6208005f81422800,0x7c5e000bf048002f,0x5f9780017e600005,0xbf548002fd51000,0x13e3d0005f85c00,0x27cbc0009f0480,0x13e0386e001be170,0x2be63000af1e800,0x57a940015e9380,0xaf990002bc090,0x14]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_18 : LevelN true n40_T 7 n40_d7_18 := n40_g7 (decHints n40_P 870 [0x27717171a1717b17,0x2b2b775bf72b7288,0xa1a2be02df17b17b,0x12b171ac2b72b6c1,0x7782820e2b75bf7,0xa21e00b110b04909,0x40453242e022a888,0x7704003300044e04,0x83f0aaa00a88a00,0xaa50056aa600a2fa,0x2330052fbba788f7,0x7223ca27b2a004a2,0x8c2a888a274477aa,0xbaaa224a3aa30022,0xf77aa7aa3ca3b7b3,0xdf7ca8cbba7a452d,0x1eab22dfabbaa922,0x1f1fa3a2b652df04,0x11df143cb2d1cb2d,0x6bc52df5610a00bc,0xe1d9fad8f1a3cb75,0x56bb52df516bc2f4,0xb74b76b6b616b2e1,0x1cb221df111cbcb6,0xb61cb16bd9f16b11,0xb61a32b7505a40,0x1a3cb75af52df50a,0x52df561a3e1a3e1a,0x11cbbba74b7aa5af,0xe1a3e1a11a111aa1,0x12b1b1ba1e282a22,0xe1a11211a11a1121,0xaa13a13aa31913a1,0x505a262df561aa11,0x2026be12df1a32b7,0x2022dca31b81b50,0x5a172df5aa32b8a5,0xab2f1a31b851b1b5,0x1e1f3e1cb6bf12df,0x3c1b569f662df52e,0xf0df111cb1bcb888,0x1670df1e1f111cb9,0x40311dfd12dfcb3c,0x542020a43cb75450,0xcaa0c043e02431b8,0x21e01e282a21e00,0x30903a1e042e0400,0x340300aaf62dfbba,0xdda9ba1b7aa6b00a,0x2df15b1df3a01bfd,0x710c1df3a0401b97,0x41cb4b1cb4b3a002,0xf1df1271431cb4b3,0x229d3a249b227c14,0x406b1df004342,0x33a1e0aaa72dfbba,0x27c223311aa11140,0x3a1e243e2a22ba24,0x2bb2552422a42a23,0x3e02bcb34232243e,0x2888a1b1e07aa704,0xa3e104000a1e021b,0x888aa7a272df72e1,0x2a1a111aa1112bb2,0xa2b77aa7aa9ba25b,0xb2bbaa9b3e288aa7,0x1df9beb25b25b2a6,0xb79b6beb3c9b9b89,0x886b6b76b2b776b4,0xb6b29b3cf8f9b3e2,0x9ba3b7b3ba6b2b26,0x888aa5a2b56aa6aa,0x6babbaa9b6ba2bb2,0x7aa7aa9ba27b2aaa,0xb2bbaa9b2e27a2b7,0x2a6]) (by decide +kernel)
def n40_d7_19 := decStates xRoots6 wBank 10 48 [0x5000b701c0a000ef,0x6e00176358005bcc,0x198002ec4d000bb1,0x63c0005d87800177,0x7513000bd520002e,0x5e9040017a448005,0xbd1c0002f49a000,0x6814180007e89e00,0x67000bd02830000e,0x5e870050007ec,0x4000bd54c002f412,0x5c0017a6f0005eaa,0x4f87f0e00a000ed0,0x6198ff340fe9e8fe,0x4cbd0cc7d104332f,0x2f0a25f8a23f8821,0xbf178512f4511f4,0x10fe078045f95201,0x37008bf048022fc0,0x400117a0f0045f8,0x51f0022f669008bd,0x7a2f8045e8600117,0x37c022]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_19 : LevelN true n40_T 7 n40_d7_19 := n40_g7 (decHints n40_P 1102 [0x9b39f761df1b6b6b,0x1b1e02e143e12daa,0xa01111b1baa4bbba,0x1b1e02e144e14111,0x111b1b6b6b4b2b6b,0xe144e10141112b01,0x1e24b2bb22b44bb2,0x2e146e14111242e1,0xb2b7b4b7b2d1b1e0,0x4e141112b02e11b1,0xaa4bbba1b1e02e14,0x4e14111a01111b1b,0xaa4bbba1b1e02e14,0x4e14111a02e11b1b,0x1e24b2bb21e02e14,0xe1bb8e14111202e1,0x24b2bb22b1b1bbb2,0xbb1e18c21bb2e11e,0x49beb9b22d22b2e1,0x9b0af9b980df9b33,0x39b000332200339b,0x2e0330242e02b9b3,0x2be3f941df0341df,0x41df0004002401e3,0xe32b422df651df04,0x14331e1400240021,0x2101e12522df66f1,0x722df841df000411,0x3302002b14f002b,0x779b3a1df30ebb24,0xb9bbbbbaa1e29b9b,0xe38c2bbbb226fbb9,0xdf33bb9ba2bb2001,0xdf30ebb261df2af1,0xa22df447b1df42b1,0x9b49b0022334e0db,0xb33220091e39b9b4,0x31e21e02e39b9b49,0xb112eb1331311413,0xf22141222018bf1e,0x22df445f1df43f1d,0x44dbc22df2e2dbb,0xbf1df9beb2233220,0x361df9b6b1e29b9b,0x9090aabbbb89f9b,0x88a21e00b110b040,0x1aa400a00300322a,0x50b110b1411919,0x1a41311322a88a25,0xb110b1611919141,0xa0111311328821e0,0xda1df1e09090411,0x288201100b110b04,0xa0a0a2e0a0a3003,0xc04c040302d1df04,0x4c04c2e04c04c04,0x2ea4c040ea1df4c,0x4abbabba541df0,0x44abba20fa20f00a,0x4bb040402b0bb20f,0x3d1df44c4444cdb4,0x20f44a3004c4040,0x9000db44bb04040,0x21e00b110b071e09,0xe0a0732e0322282a,0xdf2a000400a02022,0xa070003002701c1,0x2022e0cb070231df,0x77aa70408a1df0,0x8c4a8c27032df727,0x27132df727007000,0x207070702cb7478c,0x70702c1df71bf727,0x5e730004db7daf,0x21b8007272220707,0xf11a8210b070a083,0x5070a7abb6251d,0x300b110b051e0909,0x2e06063003288203,0x8b1df040a070a,0x40af0f1100504a3,0xb4db720804280fcf,0x16053e01010070a2,0x32772033030561,0x70bb1e050006063,0xb0afb6000505040a,0x5fb666a1e6a660f,0xb0b2e044abb77a50,0xe040a070a4e06060,0x600605330500054,0xb0bb0404070bb050,0x505bb6fb60abba02,0x7a070bb744777440,0x1e505054e65bb707,0x47707bb]) (by decide +kernel)
def n40_d7_20 := decStates xRoots6 wBank 10 48 [0x59a8022f4a9008bd,0x7a078045e8da0117,0x8bd0087d110022,0x60117a1c0045e824,0x78022f407008bd0d,0x3f980aa97eaa8fe0,0x4300d8bd9b07f9ac,0x50fa5d0fe1c06c5e,0x71a8bf0206a2fcb,0x17e3d2ac5faac3f8,0x12f408064bf0dca2,0x325ea440c97a0403,0x64bd0b8192f4300,0x7368fe038325e870,0x387f2707f079572b,0xf0a65fcde2997f3,0x7f9c07f0785327c,0x8ff388fea80fe58,0x7088b7024bf2bd2,0x464297621ce4598,0x12214bb]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_20 : LevelN true n40_T 7 n40_d7_20 := n40_g7 (decHints n40_P 1378 [0x3e6db70adb7070db,0x740bb471e5050555,0x67bb777a070bb7bb,0xbbbb777050577767,0xe070060bb222e047,0xffb6040bbbb7071,0xf7a7abb607020f72,0x6351df7151df7738,0x5056566fb67672e,0x74762fabf76627f7,0x66751df00a2b71e0,0xc0404051e0506006,0x704c2e060604c04,0xb77a50051e60404c,0x5055e65005004ab,0xf49a1df747bb0505,0x4c40409b1df43b1d,0x50500fb6461e04a,0xcf1df3e0747bbdb4,0x60161df334c1e0,0xf04700bb2b41e0fb,0x666461df04a04020,0x66747bb050566464,0x605c7f00a00055e0,0x1e05077f06006066,0x30dfdb705700bb77,0xdb74c7070202df74,0x677222b078c7a2b4,0x741e747050577767,0x50b110b14119191,0x1a41113113288250,0x10b1411919141341,0x13113288250050b1,0x10b17119191411a4,0x1322282a250050b1,0x14114112411131,0x14411210331a31df,0x18bf1eb3311b6f11,0xb051e0909014120,0x3003288203300b11,0x4c040a070a2e0606,0xc0704c2e060604c0,0xbb77a50051e60404,0x505055e65005004a,0x5413410747bb050,0x2292921a41410b1a,0x82a050050b110b24,0x29d4222423223022,0x473420011a424322,0x244724272b9b2427,0x74728825e72b49b7,0x7c77747a2427b774,0x2442b7c4b747002b,0x27c27552e2444288,0x242e242cb4b22733,0x7c3b42423bf47b24,0x4b747db7c1e24a7c,0xf1e2828222474744,0x7c3327c3b1e2ef1d,0x1e242274b2272cb2,0x4012df2427b42b24,0xb9d44bf7c24a2b9d,0x47474b44b74ac472,0x22277848288c4244,0x24223238bb222929,0x50050b110b428c1e,0x22cb322332282bb3,0xb9b3c1e2eb3c226b,0x9000221b1b2e26b4,0x4cd22df00fa1df90,0xb110b4002b000303,0x903003288209900,0xb00020003038c709,0x322282721e00b110,0x23252df002707300,0x252df1402df32728,0x2272223af7222723,0x725511271e232337,0xb227223238729292,0x223322350050b110,0x313190b90b1e1273,0x90bf1f11cb5f0df1,0x13113288250050b9,0xb110b1cb3131919,0x11311328820b000b,0xb90900090900010c,0x88206b999000b110,0x929bcbc2226b0002,0x122df2227b3231e2,0x827c350050b110b2,0x2eaf4e27c9229322,0xc22b27b2227c3b1e,0xc22b2724b2726b27,0xf56c5529b23b2827,0xfd9fc9f516c16ca9,0x5550016d1152dfd0,0x16c1613e66c6b56b,0xf00101e1557cb7cb,0x10101010101016b,0xe101010101010101,0x440c0e1b6bf1b1b1,0xb441b065e01b06bf,0x101000101076f01,0x76f41b76f10b40b0,0x4771b04001642e0,0xab1df4000cd01b40,0x1016400042e0101,0xcd0b10bcd41bcd,0x71b1b40640010040,0x74]) (by decide +kernel)
def n40_d7_21 := decStates xRoots6 wBank 10 48 [0x3104882ec6c220bb,0x461e17e03810681e,0x1c8a2dc120f0bf0,0x5f80e4916f398fe,0x507f01c342fd0b0d,0x3f88aac17f3a8ff3,0x467070b79dc7f9d8,0x413e820fe038385b,0x82bc09020af0b80,0x105bab20416e050,0x3020b710c082dc6b,0x1e041ee228105b8f,0x20b7568082dc070,0x65c96e039485b80e,0x1ce12dc07380b701,0x3f81e5895f3c0fe0,0x47f9e87f9e47f50c,0x70ff3e8ff3e0ff3d,0x11fe801fe7f1fe7,0x19c3fd063fd043fd]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_21 : LevelN true n40_T 7 n40_d7_21 := n40_g7 (decHints n40_P 1122 [0xb101000101085f0,0x2e085f41b85f10b4,0xf0004771b0400164,0x10164000400091,0x1b91f00101e22df4,0x40004b0b10b91f4,0x63e07471b0640010,0x601bc01df060002e,0xec140c1610b16160,0x10b1640c161661,0x6b51011062b5e011,0x30b009090050bb05,0xb030b30b00b0030b,0x1551288210012b2,0x62b00111e09c52e,0xdf0502b056b51011,0x2e0df506b195f1e0,0xb90b1e0fb05195f,0x90b90b00b3032e09,0x551288210012b2b0,0xb00b5600690901,0x288203300010b10b,0x9210b1a0a1aa3003,0x810b10b32322eb92,0x2929229920220800,0x800810b10b2bb323,0x7b17b6c523320220,0xf54fd12dfaf0df51,0x6666c66517d1052d,0x99f599f2e516c161,0x1b17b2b55581b81b,0x66c60011b12b2b51,0x1b56b55511b16166,0x3a95b95b5581b81b,0xd4d840df10b10b3a,0x1500b0b0101b0114,0xb2b4a441cf0e1b51,0x4422441b962df441,0xb277725b279b9b00,0x76b77284e76b2b29,0xb772a2727b27776b,0x76b76b77284e76b2,0x5000880700771e07,0x600161610101010,0x3000101050004646,0x21b4204001410c30,0xf0440c1e01b45000,0x7f0440c1e05000e6,0x57f459c05bf50001,0xe042240c2e0a62df,0x52cf051e0651e051,0x654e05051e0654e0,0x64600454505051e0,0x545554cb45001411,0x5b5588450042e654,0xb1b2b343a1b2b949,0x4408081b81f10b10,0x7b2b0c4402200880,0xb1b2bcb1ba2b0c1b,0x2cb0c221b0b1b0b1,0x881bcbd6f1b1bcb2,0x10b10b0030309090,0x288207001701010,0x10b10b303090900,0x28820700370303,0x10b10b0030309090,0x30309090001e23e0,0x1e23e010b10b00,0x10b10b0030309090,0x288204003403030,0x10b10b303090900,0x28820400140101,0x90b90b343a90b90b,0x9001102882641515,0x101010b10b303090,0x95b0028820400140,0x1530b30b30b30b94,0x9090011028826415,0x40101010b10b3030,0x909000288204001,0x340303010b10b303,0x9090900028820400,0x40303010b10b0490,0xe191911103302882,0x2df113131371e171,0x10b10b1b0b11b132,0x13131e1d70df11b1,0xb0e0b09f0cbf0e1b,0x1b09f6b446b01]) (by decide +kernel)
def n40_d7_22 := decStates xRoots6 wBank 10 48 [0x708cbfa147fa107f,0x7e0f0464f8463f81,0x1fe881fe871fe861,0x6048f657d143fd12,0x7e8d1fe8c1fe8b1f,0x478fe0789e57d1c3,0x47f028452be901fe,0x7d243f8121815f48,0x1515cbfa507fa4c7,0xfe590fe038ae5fd,0x70480f2fd261fe96,0x7f4c8ff4c0ff4b8f,0x1fe9b1fe9a1fc121,0x43fd3a3fd383fa88,0x47fa807fa7c7fa7,0x518ff510fe8f8ff5,0x781227c671fe]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_22 : LevelN true n40_T 7 n40_d7_22 := n40_g7 (decHints n40_P 1460 [0x3010b10b30309090,0x4002882040034030,0xb10b04303090901b,0x3028820400303010,0x62df110b0612df03,0x90040df4116b2805,0x10b10b0030300090,0x288204003403030,0x502df42b1b2b1b40,0xf44352df4a1b2b44,0x44242400441b040d,0xb40b3131919141b,0x88244313114110b1,0x75779495b00b0b02,0x83810b10b4434353,0x909002200880443,0x1010b10b0030300,0xb400288204001401,0xb10b11313191911,0x2929222111e23e01,0x810b10b7b7b32322,0x29022828d022b080,0xdf25b20e5b2b2b92,0x77b7b22b21e2b730,0xb6b2b8d5b5b4b72b,0x9292272b3b2888d6,0x810b10b29b323222,0x2929223323223080,0x810b10b2bcb22323,0x2302282bb022b080,0x10b10b3030909032,0x389495b0028823e0,0x7c10b10b441b2b38,0xc0220388305051b,0xb881ba2b0c1b7b2b,0x1b0b1b1b2b14f2bc,0x1bcb22cb0c221b0b,0x9090fc0df1b1bcb,0x10b10b0403035500,0x9130032882003030,0xe010b10b31311491,0xb27b2b2b39931e21,0xa2b452df2a2aaa27,0xb6bbbbbaa4b72b7a,0x9292272b6b288bb6,0xb242223238422722,0x322308082cb10b10,0xb1e2faf1e2423223,0xb22729b1e27227c3,0x229b26b2827c22b4,0x10b10b2bb3232929,0x2b24233232230505,0x3a3a1b2b95b95b1b,0xb080810b10b1b4bf,0x9044200208801b6,0xb10b070303570079,0x3bb78282303010,0xf50c06b1ac440df3,0x5bfc676051ac460d,0x7338f7a4f0df6979,0xb10b66050df66373,0xb267f6171516510,0x191911001bbf70b2,0x70df19b313139b2e,0xb0b2050510b10b17,0xb13319b9b0ba20b9,0xb95b95b2b1b1b0e2,0xb6c3a3a2b1b1b0e2,0xb1b0b1e1b360df1,0xb1b6c360df1b10b1,0xba62df1b01016c11,0xb9d0b1b00b9d0b01,0xb60912df17b15511,0xf82140df0762df10,0x530309090141472d,0x82825e010b10b660,0xb10b0430309092e0,0x40033082821e010,0x400040090940f400,0x100010b10b03034c,0x40f42e082821b410,0x303540004090909,0x21b430300010b10b,0x909eb1df4000828,0x10b10b03035409,0xc1df700082823030,0x730303570909096,0x828230300010b10b,0x909097c1df72e0,0xb0730303332df70,0x821010171e0710b1,0x90954000400082,0x9010b10b909094c4,0x90940f4000828290,0x10b0303540004090,0x111008282303010b,0xb10b11313111919,0xf1df45b111e23e01,0x383848444a949499,0x48383353510b10b4,0x42224292929bc424,0x4410b10b27c23238,0x59495b2223230505,0x5410b10b60b343a4,0x95b4555828201015,0xb60b343a4e12df94,0x8282010155410b10,0xb65323222929255,0x3e202008085510b1,0xb10b65323222929,0xb452220200808551,0x343a4f12df459495,0x55410b10b60b4665,0xb558080401015145,0xb44602df42b441b2,0x1b140df444a441b2,0x2002041b424200]) (by decide +kernel)
def n40_d7_23 := decStates xRoots6 wBank 10 26 [0x70e0092bc1e1e49f,0x5e038145780e0495,0x2dc2e03caf1780f2,0x65b80e1196e21846,0x107701c6c2dc1e10,0x409a5d8103b9775,0x441134bb1b04d2ec,0x58461e176040785d,0x3b020782ec120f0b,0x17a041425d811529,0x32f81e080bd2a420,0x465e00431978010c,0x201]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7_23 : LevelN true n40_T 7 n40_d7_23 := n40_g7 (decHints n40_P 774 [0x23373e2702df7222,0x3323727222551127,0x3b1e2eaf2227c222,0x72b2b4b2271e26b2,0x1e2b29b8227c2b22,0xb22e2b25b25b2b9d,0xb72bac2b72b4bf22,0xe6b76b72b9d4b2b4,0xb27b2b2b778288d0,0xbf2a2a2b9d2b2b27,0xb2b4b72bac2b72b4,0x8bb0e6b76b72b9d4,0x74c1df77bcb77782,0x7132df7a2277cb77,0x82e70b70bcb7223e,0x7bcbb70df2266778,0xb220ecb7c7b04f7c,0x87c8cbac22dfa5dc,0x70df22cbc70dfcb8,0x2df0ecb0b7c0bcbc,0x221ecb1b1b18f96,0x1410c00303000101,0xb4041e021b420400,0x417f041e0663e01,0xe212121802df4222,0xcb4432323552df42,0x2220401e421410c2,0x1e06b4663e022424,0x13fe1041b4e6f04,0xbb1412b1e25e09e1,0xb42444fb141fb141,0x416101010103e421,0x1010061e04646061,0x1040c1416101000,0x41b41b040001401,0x40010198f4000400,0x10c40c10101f22df,0x1b441b10100016,0x4606141610101010,0x10001010061e046,0x40101040c1416001,0x1b40041b41b04001,0x4010101cb1df4000,0xc40c010165f4000,0x441b1b4101000161,0x171610101010001b,0x416061e026720606,0x6726676171614161,0x300710106646462,0xb9b209b1fb19b003,0xb09b1e0221b1b4b1,0x2b72b2b51712b1b9,0x5050555161666373,0x1902df71e2002475,0x7323238c72e21212,0x2727222050516162,0x106116053e090902,0x606100123b3b201,0x4c04048f0702b2e,0x4c04c0050060604c,0xb50051e60404c070,0x6500500448f2b772,0x17472b050505055e,0x1e25e024fe]) (by decide +kernel)
def n40_d7 : List (List Nat) := ((((n40_d7_0 ++ (n40_d7_1 ++ n40_d7_2)) ++ (n40_d7_3 ++ (n40_d7_4 ++ n40_d7_5))) ++ ((n40_d7_6 ++ (n40_d7_7 ++ n40_d7_8)) ++ (n40_d7_9 ++ (n40_d7_10 ++ n40_d7_11)))) ++ (((n40_d7_12 ++ (n40_d7_13 ++ n40_d7_14)) ++ (n40_d7_15 ++ (n40_d7_16 ++ n40_d7_17))) ++ ((n40_d7_18 ++ (n40_d7_19 ++ n40_d7_20)) ++ (n40_d7_21 ++ (n40_d7_22 ++ n40_d7_23)))))
theorem n40_l7 : LevelN true n40_T 7 n40_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n40_l7_0 (LevelN_append n40_l7_1 n40_l7_2)) (LevelN_append n40_l7_3 (LevelN_append n40_l7_4 n40_l7_5))) (LevelN_append (LevelN_append n40_l7_6 (LevelN_append n40_l7_7 n40_l7_8)) (LevelN_append n40_l7_9 (LevelN_append n40_l7_10 n40_l7_11)))) (LevelN_append (LevelN_append (LevelN_append n40_l7_12 (LevelN_append n40_l7_13 n40_l7_14)) (LevelN_append n40_l7_15 (LevelN_append n40_l7_16 n40_l7_17))) (LevelN_append (LevelN_append n40_l7_18 (LevelN_append n40_l7_19 n40_l7_20)) (LevelN_append n40_l7_21 (LevelN_append n40_l7_22 n40_l7_23)))))
def n40_x7 := toC16 n40_d7
set_option maxHeartbeats 0 in
theorem n40_len7 : 1130 = n40_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n40_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 1130) (nx := n40_x7) hs n40_cfg n40_l7 n40_len7 rfl
def n40_d8_0 := decStates xRoots6 wBank 10 48 [0x7034a32fc064a8bf,0x663f80c3997e518f,0x352c2fc06a98bf1,0x6030b05f81a2c17e,0x14bf1607f038582f,0x6d4e5f94a3f81a5,0x401034bf0180d2fc,0x780a0697e1681a5f,0x3f0400d2fc2a034b,0x17e1f81a5f8ba069,0x52fc03034be0680d,0x1a5f8180697e0881,0x34bf0d80d2fc000,0x697e1901a5fa5a,0x1c0d2fcb9034bf02,0x2f81a5f8600697e4,0x438034bfaa00d2fc,0x780c5317e0381a5f,0x62fc064c8bf2987,0xc5f85a0317e008,0x3018bf058062fc47,0x160317e1280c5f8b,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_0 : LevelN true n40_T 8 n40_d8_0 := n40_g8 (decHints n40_P 2750 [0xf0df3d415c144222,0xb44004a114d4fa47,0x774a7a47b224222b,0x4aa226d248842744,0x1100cf00540aa422,0xb000ed7b014b1000,0xb41e07d042c40203,0x47b4e2f041e00c47,0xb0003036e04001b,0x3e00b0b0010ab100,0xe07dee02c0020008,0x5e06c440c1e1b06f,0xf0001105401b441b,0x1da01311df100c4,0x1e0c01df4020bb00,0xf041e00c4a400f04,0x93e04001b4bb4d0,0xb0010ab1000b3e09,0x4df00200083e00b0,0xe1b5e000f0ffe0dd,0xb441b5e021f440c1,0x1011189f3e10b411,0x141e147f4121bb14,0x11bb4bb2e41d142e,0x4e107f115c41e14,0x3311145c41212101,0x111e21e01e1f1f14,0x473f5b4311141114,0x3b3b240047b1141c,0x102f1410f5b41112,0x7b24004a11431fa4,0x5c49114441141124,0xbb24004a11479fa4,0xe0f5b415c1411124,0xbb24004a11430fa4,0x1a1c1a4114441124,0x21e01e11c1ae43df,0xe1a121210107e11e,0xfa5ce0f5b1a15b2a,0x540ba1e10b41c31,0x8e122848bb22541e,0x14110f5b12121010,0xfa121210101e15c,0xa1a12101a70f1413,0xb242040407b02141,0xabf14484f5b40007,0xb114ac0df9c0df41,0x45b400023b3b2447,0xc1f04647b651f00,0x554004007b774554,0x5303350550b3df2c,0x150b5e64dfd64df5,0x25858521e50b515,0x5b0705b2e06064e,0xb0f0702b2e060604,0x505055e65005040,0xb4f2283b27472b05,0x2ed7b214b1222112,0xe2bc243b3b222400,0x23b23b1e47b47b41,0x9395c4423b22245e,0xa4333445c4919331,0x24db24004a11479f,0x1c473f5b49994411,0x123b3b240047b114,0x4955400411441141,0x1df0042c49090009,0x540e9f04564fb6c8,0x5b499944001b7745,0xdffbf41bbf14484f,0x23b3b2447b1148c0,0xf00422f400442c00,0xb92922240044b50d,0x4b44b42e24929823,0x229995e2823b21e4,0x7b214b1222112b4f,0xe24223b2224002ed,0x40003b22247b23b2,0x400032f04932df0,0x6116922df0433300,0x2e099011242b21e0,0x203b011ed7b014b1,0x11418f400d6f400,0x2df0400040040110,0xb62e04000f2f04b4,0x990001e21e0644,0xed7b014b100011,0x23b07b0004404020,0x4eb62e04cc042000,0x990001b42b41e06,0x203b0007b1100110,0x2df1eb33145e0440,0x33119b33141f14ec,0xe1991111e21e02e1,0xeb11cbf411212105,0xf1eb33103e19b1cf,0x119b33160f146e2d,0x1e14e2df1db3331,0x23f119991e11e21e,0x210101ed1114b2e1,0x3b1db25e19beb141,0x1370f1416b1c11c2,0x991111e21e02e133,0x137f011fc0df06e1,0x1201e16b111c1212,0xb49b10f41e90041e,0xdf447b47b4e83dfe,0x7b3b3bbc447d4f83,0xb5b9b5b9b5b999bc,0x3b5b43f445b7b5b7,0xb7b99961f7b3b63f,0x3bdb9b44a0f7b4b9,0x4b447b6b446b9b3b,0xdb6b447b7b3b3b7b,0xf3b43b6b2e43b3b,0x33050eb3e05040a,0x901127721e06116,0x110117b00011a0f9,0xf01001040eb03b02,0x44f3df2eb1e2db22,0x3df2db3332e280f2,0x11e22b002ba11a1f,0x7b111e211db92921,0x127beb242112b002,0x41111c6b112db122,0xb0fa11aa334330fa,0xb95b1123ceb2eb00,0x7b441c116b1c1c95,0x3beb264f00eb7b11,0xdbdb441133f2eb0e,0x1e83df1ceb001441,0x11af1f14131fa431,0x1123ceb2eb0051fa,0x1c11eb5b5b95b95b,0x213f00eb7b117b44,0xdbdb441991c23b3b,0x1c133102f1419b44,0x92e11e21e01e11c1,0x1e1411203e19b91,0x22db1991c1212101,0xf2eb22264b4b6200,0x5005222c0f24994d,0x12200db9292001e2,0x3b27b7b17b1212,0xb0046b40220eb242,0x774500500064eb6e,0x1eb40049495b001b,0x3b3b2441417b0014,0x6eb004eb40440002,0xe2f04055400064eb,0x445b9495b002b774,0x2441417b141eb400,0x3df0444099423b3b,0xc1f040c4eb41e0f8,0x92e01b42b45041e0,0x1017b1011e0490,0x31114099403b0240,0x41e01e1b64df1433,0xc4df1433133112f1,0x101e149191111e2d,0x14141212102e141e,0xb2beb4beb4b2e26b,0x9294e23b23b2b1b1,0xb7b17b121211e26b,0x223b23b22202b027,0x1b1b2e7b1e2bc27b,0x223b23b1e2823b2b,0x121211e27b229292,0xb3b9922207b0217b,0xc64df14333111423,0x95c14111e21e01e1,0x907f2e1491933193,0x20110005e1419191,0xe0646c62e0414211,0x1b42b4aa4df042,0x400909000909504,0x1012e0909090cf2e,0xb0101ed07b0860df,0x41e043b0021e0404,0x5f0df4f0df415c14,0x24bb244a11467fa4,0x4a6a45d0df004000,0xb77455406d0df046,0x590995055400400b,0x4df55bb3dfab3df5,0xb515150b5164df25,0x64e025858521e50,0x60408af070bb2e06,0x5040a070a2e060,0x47bb050505055e65,0x12227f2221128427,0x422240021da2199f,0xe4a4a48c241e206f,0x2a22245e29d0df22,0xf004303000343554,0x4564fb650f4d71d,0x44001b7745540f7f,0x3334439ff8f415c1,0x24db244a11467fa4,0xdf40044b8f4d5f00,0x2432322240044350,0x4cb44b4241e23238,0x33222114e282421e,0x21511df12227f223,0x241e2422240021da,0x9b3e282441e2cb22,0x77117282f299282,0x11a233222111e270,0x11e2429b112002b2,0x3e28241121182f21,0x771173a211282a,0x322112331e282a27,0x24222a33200a211a,0x2b88411333a3331e,0x7b889b1b1b41b1b,0x564b4b62bdc7b0,0x33a2b112b0028825,0xc2b449b0022a11aa,0xb227b1e20022b00d,0x1b1b774b9b76b6b7,0x33adb119b2228827,0xb2244db009ba11aa,0x42422b2b6b226,0x92e0c8f04202df04,0x6116049f1df0499,0x3331e01123b3b21e,0xa014cf1009f0df00,0x5f04040202b0111d,0x400114040110c]) (by decide +kernel)
def n40_d8_1 := decStates xRoots6 wBank 10 48 [0x70a8062fc05018bf,0x7e0980c5f8200317,0x2fc50018bf084062,0x45e84e0317e3300c,0x18bf038062fc1a01,0x317e1d80c5f8620,0x4062fc4e018bf00c,0xc5f8180317e08,0x29018bf000062f40,0x100317e1900c5fd,0x7224062fca4018bf,0x7e2f80c5f82e0317,0x2fd33018bf4ac062,0x43f8880317e0780c,0x1c062fc37018bf01,0x5fd543f83c0317e0,0x4bf11c012fc2d004,0x97e128025f82c00,0x12fc0b004b702c0,0x25f80a0096e028,0x4bf0400127c2a,0x260097e080025b82,0x21004bf0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_1 : LevelN true n40_T 8 n40_d8_1 := n40_g8 (decHints n40_P 3044 [0x111e050462f04000,0xf042e06116e3f340,0x1103324bb2132d,0x331da01711df1003,0x400c01df40020bb0,0x4033343330b01df,0xe0c3f04c42df0400,0x1e21e0644b6044,0x811df10003300110,0x4404020001da01,0x2df0420002cb0cb0,0x41e0649b6041e046,0x3300110001b42b,0x40040202b000a11,0xb1112b440009b400,0x91e126f14082df19,0x60060b110b1e5f19,0x9f113333e123b3b2,0x4121cb1ebf101116,0xb1e1e5fc5f4e19b1,0xe10b0b40b0ba111c,0x60b0ba1e10b3a4,0x13332e1332abb26,0x7f41121bb1601df1,0x333a3331dbf9b114,0xf14792df19b111a1,0x1e10b192f4e12d0d,0x1b771b50050b0b1d,0x4121cb1a1e1334e1,0xcb103e192f1e19b1,0xe1ac14ac1bb1e11d,0x61b1b60b110b1bb4,0x1e1334e1282a1e2,0x1bb1e19b141212b1,0x70df19b2db22b23e,0x9b60b110b16b1e10,0x34e19b4b9bcb621f,0x1df11211df02e13,0x16ba121cb1501df4,0xbe6f4111cb111d11,0xf4903df3ce0df39,0x49b114df2df9b117,0x5fe32249b2241e0,0x6b121210101e142f,0x1cb12101080df141,0x42040402b021416b,0xc1a9919915c146b2,0xc3ae43df1a999111,0x1311e31e21e01e11,0x14111a121210101e,0x333a19b21e133311,0x2f0990509b3e0504,0x123b3b21e061160b,0xb0211011a0330001,0x11b2f10010409b02,0xb243b2bb222d5f00,0xb173df2bb9992e23,0xe22b00bb7b11bb2b,0x2a112233222111,0x2db12219b242112b,0x4910f5b42e1211bb,0xaf7b117b1c6b5b99,0xa441123b3b29b008,0xb2a4f009ba11aa33,0x11d8f29b9b2cf3d9,0x6b14415cdb445c9b,0x1e0f5b4911006b11,0x17b9b3df9b9b5c14,0xb7b29b005d0df7b1,0x9ba11aa33a441127,0x35c29b3d2ee0df00,0x119b445cbb44aa13,0xa50a3e050401109b,0x3277250a2e061163,0x233011a300310103,0xa30330004000a0a0,0x82a1e2112b8f0333,0xaa11a8c3a222824,0x1212331e282a22b0,0x422332b002a11232,0x333ade0df9b2206f,0x11a9b11a11333a32,0x1a3332abb29b00aa,0xaa11aa33a17e0df,0x4f2aa3cfbba229f0,0x3a3a343a3a3a3339,0x9b3df9b49b30f44e,0x4634df44a4a49333,0x338cbb4bb8c4400f,0x2fae5febaaebeba3,0x6bbb82febbbeb44b,0xfbbad3f442ea6b44,0x44a33349fbbadf0d,0xb6b44abbaf5fa92f,0x1e16b44bb2e4dc4b,0x9ba0b1a1e11d141a,0xa3136e19ba9ba9ba,0xa12101a41a11a2e1,0xb4b62bb2002133a1,0xf24a94df2bb2226b,0x12001e2500522254,0xb1a12200bb323212,0x2257f422002b22bc,0x9b00402202e0df9b,0x45005000649b66b4,0x4343a1419b001b77,0x29b4244141a400,0x49b69b49b0040440,0x774d0f0405540006,0x44a343a1419b002b,0x3429b4244141a400,0xb4634df041e04403,0x41e06d0df040c49,0x1010001b42b45,0x24000101a0004303,0x10b141e1033402b0,0x46143e16141e00b1,0x101e143134e11b77,0x1e2141412b12101e,0xb1bbb9bbb9bbb2bb,0x214e21d4df2bb2b1,0xb021a11e2bb32321,0xc2bb3e2429b22202,0xb1b1bbb9bbb9bbb8,0x12226d241e282bb2,0x1a11e2bb22323212,0xbb249b3322202b02,0xb77bb9b7bbbb7b22,0xe28849d0df247bb2,0x2bb3a3aaa19b1bb3,0x1e409b0bb1a1a9b2,0xe10b1f5f1e19b332,0xb2a61b1b60b0b1d1,0x9b3e1f6f14288a88,0x13af0dfde17d4df1,0xe12111d111f5f313,0xdf1901dfcb3d11d1,0x3d1a1e0df1011a01,0x44b6041e01419bcb,0x3e072f0428821e06,0x30101000bd4df04,0x20101a2b3d00043,0x91915c4040402b1e,0xa1e10b4342f35c5c,0x848bb22541e0540b,0x121210101e14e322,0x1a2e342fae31415c,0x402b02141a1a1210,0x10b141e19b242040,0xb44b464460b0b41e,0xb31113130b0b411c,0x31389f2e141e10b0,0x1120114441e14131,0xe0646c6041e014cb,0x1b42b49a4df042,0x12e0303000303504,0x30303c4f2e040010,0x11d0ae6f40560df,0x22b41e0406e0df01,0xb73c47b224042b00,0x8b24888427447744,0xb3d38b38843232e2,0xb9b5c414117f43dd,0xd34343d4f4a42249,0x242040444141adb3,0xb9b91914b42249b4,0x10bab330b30b3334,0xb22541e0540bab1e,0x10101e14e3228489,0xab00fe31419b1212,0xab11ab1ab1ab1ab1,0x9b242040402b0211,0x2244020885884225,0xb4222447b1df2b42,0x4244ac44b48b1dfb,0x42b00444224888,0x4566440bffb462b,0x2b771b45540b91df,0x20df1b2b42b1b2b4,0x8854772e41b16f45,0xb799977887225227,0xdf2b7121777c1df5,0x70028827771178c1,0x500567762b0071b,0x770072b70e2b7470,0x52278852b002e72b,0x1df7b71217788722,0x711728fa733377cc,0x1b72b00700288277,0x72b7470050056776,0x72b003e70072b72b,0x77dd7b723b2771b7,0x1df2d1df729d1df2,0xb0071b728823e73d,0x7750056776db007d,0x2e72b2bdc7fd71b7,0x599900cc0547776b,0xcf1df051010004f0,0x67e023b3b2056115,0x401b07000660035f,0x52e040005006040,0x621df42e05050550,0x11df2c90992c05cc,0x5a9f021df05cf05e,0xf0551e01b5fd5656,0x9ffc60481df000b9,0x1b086f6221df60c,0x61e0faf404c2f01b,0x2b01b0c11df2c2c0,0xc062c040d11df2c0,0x40f11df02b01b0f,0xd441bfc6461b6fc6,0xf0510100042df05f,0x1514f0533300a12d,0x25f67e0251b20561,0x40401b070006600,0x50550050400053e,0x5a02dfb31df42e05,0x5e21df6cf0931df0,0x231dfa2f303397f0,0xb9f1e01b5dc56565,0x1df60550571df000,0x86f6331df6087f43,0x1df404e8f01b01b0,0x2b01b02af061e02a,0x1b0f9f06040a7f0,0xaf0407cff21df02b,0x1be4f6461b683f61,0x52e0d42df05dc44,0x5942df052e0842df,0x1df69e0288205656,0xe07070500066008a,0xf051e05500066051,0x502e52e052e0662d,0x51e01e621fe01e50,0x752df052e0762df0,0x56565b52df052e0,0x70006068e01b51b5,0x51e65005de0501b0,0xf47471b000550050,0x5862df452dfd41d,0x546f141df0941df,0x441df341df0841df,0xc2f1e01b5db56565,0xf000e8f0471df000,0xb0660541df60381d,0x4af061e05551b01,0x36f060406b02b01b,0xaf60406b02b01b0,0x156b441b6b6461b6,0x6116565182dffb61,0x1166972df5b69996,0x110bb72dfa72df61,0xfb660023b3b2660b,0x1df0fb500181df00,0x44fb1b771b5560c9,0x60062ce41df291df,0x662af6c11df62c66,0xffb61154af0066fb,0x611166116565092d,0xdfa633366b82dffc,0x264b2660b110bc82,0xfb50066fc00fb00,0xb1b771b5560d91df,0x66006fc6191df44f,0x36f0066fb66f9f]) (by decide +kernel)
def n40_d8_2 := decStates xRoots6 wBank 10 48 [0x709c012fc66004bf,0x7e1f8025f87c0097,0x2dc0e004bf068012,0x25f8760097e18802,0x4be010012fc0300,0x97e088025b8080,0x12fc00004bf030,0x25f8040097a01,0x8004b71f0012fc2,0xbe0097e180025f8,0x72a4012fcdf004bf,0x7e078025f8da0097,0x4bf0047f110012,0x60097e1b8025f870,0x1c0127c1e004bf01,0x318025f0400097a0,0x42d2bd3c1fd3b1fc,0x5a5f8061697e12,0x6d0b4af0202d2fc0,0xff558fe0785a578,0x7038472f8da1fcbd,0x408e5f8002397]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_2 : LevelN true n40_T 8 n40_d8_2 := n40_g8 (decHints n40_P 3525 [0x166116565ac76115,0x611166992df7b611,0x2660b110ba92dfbb,0xb7001b1b62268886,0x55609bf075677001,0x1b671b1b67471b66,0x61b71b4e6766671b,0x92dffc6111669cfb,0x92dfe92df611166b,0xb6660b11610b0b6f,0xfbfc00fb9c6cb64,0x91df0fb564081df0,0xfc6661b771b5560f,0x466fb6686f66e4f6,0xdf0751df3306b2e6,0xdf999003305053c2,0xdf333003b2df0151,0xb7b117b5b2df0351,0x60fb4e023b3b209,0x1b07050000a1df00,0x251df5e0091df040,0xdb331e09b0e50df0,0x11003305058e2df0,0xdb333000e2df0db1,0x9bf0f11db3e2df0,0x9cf0002c2e02882,0x66009a1dffb1e,0xb0401b050001a1df,0xd40df0db73e0700d,0xf51df1bdb0009b0,0xdf07af11100c03df,0xdf0d51df33300cf2,0xb206bf0f11f0f003,0xdf00060fb6e022b2,0x50f01b07050003a1,0x50df41e02b1af7e0,0x105052b2b0006b01,0x900943df0f4f1101,0x33300d43df0a5f99,0x1124f053df0071df,0x3e023b3b2071f24f,0xb0b9f0005000fb06,0x41df3e04075f0701,0xdf000d61df2b000e,0x71f0060df0f61,0x5909505559099505,0x502c51e07e505055,0x5605055561df000,0xe0861df005005505,0x2c02c0702b06061,0xd5f09af0702b0606,0xbdb22572b72b5e60,0x2b5b221b3b3b53b3,0x2bbb073df5bdb999,0x117b273dfbbdb121,0x1b770028821bdb7b,0x500561bfb62b00,0xdb07701b2bdb441b,0xbfc1bd50df1b2b2b,0x992c5b0001b00db1,0x5f8af373df5b56f9,0xa73dff3f1b83df10,0x26b6b7b117bb73df,0xdf0075f440023b3b,0x6b0556b6fbfb6461,0xf7ccf7b5f1b5c2f0,0xd61df00761df1bc7,0xbdbd11df42c42c2c,0xdf00a7faaf0440d,0x9006b006ba50dfa5,0x93df0555052c01e5,0x565e93dfd93df50f,0xf4f55002b57b5556,0x2c05551e6361df00,0xf0042c1b771b52c0,0xe51e62c151df2ca5,0xdb77db5e11df52c1,0x5656cf52c4456f,0x3df1e592c55141df,0xf2a3df1e56b3df4a,0xf3e5655565553a3d,0xdf55aa3df555ba3d,0x51dfc71df8cf4b3,0xe11df1e51e6261df,0xe62c4456fdb77db5,0xdb77db5e21df1e51,0x5e6561e57af44baf,0x50505747db46f7e5,0x3035055530335055,0xe0851df0051e07e5,0x2f0aaf0702b06062,0x50560505590f5002,0x606161df00500550,0xe60b8f0caf0702b0,0xdb1212b2b72b72b5,0xdf1bdb2250a3df2b,0x332ba221b51b55f3,0xbdba11a0f3dfadb3,0xb2b02b01b0028821,0xb00500561bfb6771,0x78bfdb1b4dcf41b1,0xdf2bdb07701b2b7,0xf1b00db1ba8f1be4,0xdfbaf11c1aa1dfb0,0x3dafa0001a3dfc93,0xba11a104dfa15f33,0xf075f0023c3c26b6,0xf251dff61df0651d,0xb6fbfb644f11df9a,0x1df1b5e8f06b0556,0xdf1b6af7891df7a8,0xf4f21df4caf00a51,0xf650df0440dbdb7c,0x5df0556b006b650d,0x2a3dfd93df5030,0x565505654df01e53,0x4f00bb5054df5556,0xf4c071df0551df0f,0xe655021df54c351d,0x71b590f0a2f05551,0xf1e51e600450f1b7,0xfdb77db5231df5a2,0xdf00565d51df4415,0x1e5405df4c1e5341,0x54df553a3dfe93df,0x4df3e56555655536,0x64df55b54df555c5,0x64c451df4cb61df5,0xf4c77db5a9f1e51e,0x31df1e51e64c44f3,0x1df4415fdb77db52,0x1df7e55e6561e5d5,0xdf0511100747db44,0x654df053305054a3,0x2b2056115254df05,0xf0005000606be025,0x6040daf0702b097,0x701b090f00050006,0x1112e050504050f0,0xdf06333007a3df06,0x3305050b110b854,0x262b206794df0633,0xe086f06063e066e0,0x701b0c31df00051,0x901fe5000604093f,0xb9b9b71f8a4df3e5,0xb77db577f1e51e6e,0x1df1e51e66b446be,0x56b446b9b77db5a3,0x76b66f3e55e6561e,0x8a3df051110074,0x56115954df05333,0x4be0251b2cc4df05,0x590f006006050,0x2222b2b04040701b,0x2222bbb9a3df2bdb,0xc4b4bdba54dfbbdb,0x822d4df1bdb1b6ba,0x2b01b1b2b1b1b28,0xb340df02b01b1b2b,0xe1b6b05051b6fb61,0xb522255744777440,0xdfbb522255aa3df2,0x7225875556565b54,0x1b50701b1b51b1e5,0x2e505054e650701b,0xe3b55477071b551b,0x5df2b55ba3df7b50,0x65c54df054df5510,0xd51b52757883e565,0x65070dbdc5070dbf,0x755db5550505554e,0x3df07111007401b4,0x17e54df0733300da,0x3033050528820771,0x71e078e03d4df073,0xd31df1e050070060,0x6040e7f2b7070007,0x1166ea3df7b61116,0x160bf54df154df61,0x2688862660b0b611,0x4df761151165658b,0xfc7fcfc6fb61b66d,0xdf7a8f83f6fb6070,0x66b7f7070acf7681,0x6566fb67672e686f,0xaf666e31df70505,0x52e0747bcf16f766,0x64df052e0fa3df0,0xd4df052882056565,0xe05060066605be0a,0x9505504040500051,0x50550b3df2c55909,0x164df254df553033,0x8521e50b515150b5,0xc005006064e02585,0x6060402c0701b02,0x50f0701b090f0050,0x5055e6560055040,0x1007471b66f1e055,0x4333002b3df0411,0x2b204f0f114364df,0xf043303305050024,0x2c1e02bf3e0dd4d,0xb0060450df1e0400,0xb4a41df1e052e04f,0xfc611166047001b2,0x454df6111663b3df,0xb0b611160b464df,0xb0b546cb64b666,0x40fc460b0b611511,0x642e6040d81df460,0x41df405056546664,0x3df052e0667471bb,0x6565564df052e04b,0xfe01b51b58a4df05,0x52f0600602e60502,0x1b7471b66f2e0550,0xb3df7b723b277700,0x554df72205df2775,0xb27888723e7664df,0xb8b7885080225478,0x70f71df7fddb7478,0x81df2b4db7472c70,0xe7e51df7070d7f7e,0xf705057541e76761,0x52e0741e747c41d,0x90501e50502e52e,0x55ee01e61e0517fe,0x93df5510505df150,0x4df654df556b3dff,0xf521e56515155516,0x6064e02555105d,0x5f0702b05cf005,0x2b097f0050060604,0x6560055040daf070,0x841df1e05505055e,0x550b3df2c557472b,0x5df5510505df150,0xe565151555405df3,0x6064e0253b53b521,0x2c0702b02c00500,0x931df0050060604,0x55040aa1df0702b,0xf1e05505055e6560,0x19112f47472b941d,0x4b1df6e3393df9b9,0x1e0540b9b1e10b43,0xe14e3228489b2254,0xe31419b121210101,0x1190df3e34b1dfc,0x1b021419b1cb121,0x191669b242004004,0x744df63131664b69,0xb0560bab1e10bab,0x8e126868626560b0,0x2e1414b1711b1010,0x415b1df1711b1010,0xab1ab1abab1abab1,0x6060611ab11ab1,0x1df88b8b7471b006,0xb28b8b28b8b6e2ad,0x1e2881e2880e8b28,0x3b23b4e24e84b888,0x24b23b23b23b23b2,0x44b2426b2422b24b,0xb3b21e46b446b4b4,0x22211229929bc223,0x222b002ad7b214b1,0xb442b1e4b2e243b2,0x2bc1e246e2823b22,0xb2227b7b23b22242,0xc22b74dfbb221123,0x21f24df122233238,0x5e23c2222b0020da,0x2b44bbcbbb4bbb24,0x228c1e244e282bb2,0x42b0046b1e2cb24,0x66447f4dffb462b0,0x771b45005da4df44,0x2b242bb1b2b2422b,0x41b9b1df4b44ac1b,0x7fe24774e428824,0xe22b1b1b2b13fe28,0x2b1e29b4b4b9b4b2,0xb2e2ab1df21b2b1b,0xb2cb2228b23b2228,0xb20b0b8b8b28b8b0,0x8b8b81e8b2ea4df8,0x3b23b3b23b3b1e28,0x23b23b22822823b2,0x21b22b24b4b2cb4b,0x2cb6b1df82282288,0x4b4b1b1b7bf4b2cb,0xf3e81e4b7bf4b222,0x840f81b16f1b9b1d,0xe33b3b91913b3b1e,0x1e0540b9b1e10b45,0x1e14e3221e82254,0xfe313b13b1212101,0x1419b18121014b00,0x3b88288204040802,0x31f6f43b3b91913b,0xbab644dfeb1df31,0x40b7bfab11ab1ab1,0x80b80b8285404045,0x3b181813b13b8e12,0x1cb1df2e13b3b13b,0xab141db1df181814,0x17bfab1ab1ab1ab1,0x3e81e41e8ab11ab1,0x72f43b3b90903b3b,0xb4544df0c1df3030,0x41e0540b4b1414b0,0x3b03b4e022e8285,0xb04b03b03b08082e,0x4b0401bf08082e04,0x84b444b4b2e84b00,0x32123e8004004080,0xe122231321222313,0x91e23b2999200221,0x112112210101e199,0x2121210102e12122,0x121017b21216c1df,0x2b020217b17b1121,0x283c1e28a4e202b0,0x211a7f3df223332e,0x29223c26b112002b,0x2f2112226c1df229,0x2823c27007711728,0x1182f21222b2111e,0x85867762b0071b71,0x7005005252878272,0x795b972b2b6b74,0x8821e7171712b177,0x72b0002]) (by decide +kernel)
def n40_d8_3 := decStates xRoots6 wBank 10 48 [0x62fc00500bf4fc7f,0x23f8100b17e0002,0x5b2fc2a16caf5,0x25f80a1297f560fe,0x14bf174252fc1009,0x1297e0884a5f8341,0x252fc08094bf000,0x384a5f8701297e18,0x7f00ca72fc741fc0,0x165f0260597c538,0x2cbf00c0b2f831,0x100597e440165d80,0x1040b2fc6c02cbf0,0x6268165d80e0596e,0x87f1d47f020752f,0x5f9503f8005417ea,0x4bf084052fc13014,0x297a1380a5f8a002,0x52fc1a014bd1740,0xa5f8220297a018,0x5014bb000052f400,0x1e00a5f90]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_3 : LevelN true n40_T 8 n40_d8_3 := n40_g8 (decHints n40_P 3136 [0x212120b2223233e2,0x229292e20202520b,0x9c1df05fe2929282,0x1e22b1b1b7b02fe2,0xb1b2b1e2eb7b4b7b,0xaa222eb11a1e21b2,0x14df00aa11a3f3df,0x7b2a222b24dfbba0,0x27a2b77aa7aa9ba2,0xaa9b22ac1df2a88a,0xe28a221122a6b2bb,0xa211a8c31e28a1,0x321211e2a222a332,0xe282a2700771173a,0x7113a2e32a3331,0x827285867761b72b,0x6b74700500525287,0x71770073a3717b17,0x2072b00028821e71,0xb212120b3e292922,0x2223232e20202520,0x1e2a3f13fe232328,0x9bacba1e22b1b1ba,0x801e21b2b1b2b1e2,0x8886885e0e62df0,0x1e01e623fe01e802,0x81b2b1b8a82b112b,0x2b3332ba1ba1b83c,0x6b0022a11a6f3dfa,0x2b2b07b07b6b3c2b,0xc2500564b4b62bdc,0x1e2b008b22b8883,0x592925520020dc2b,0x150b51b53232551b,0x28b8b08b2e20b515,0x26261e2855505852,0x622b22b2e21b5255,0xb22b2e21b5255262,0x1e628b8b2561e522,0x8b21b2e5228b8b22,0x8642df1bdb0088b2,0x33a2b112b001b81b,0xdf5dc0001b56116a,0x7777b221b2244f22,0x222ac71b1b4b4b1b,0x1b1bc6fdb1b1b288,0xc1b2bdc7227ecf6b,0x588b1b8b0084242d,0x2b006b2b006b0028,0xf56b0001b566b4d6,0x1b7b220e1b44f52d,0xb21b1b71b4b72b22,0x72b6b778b21b8881,0x2733241b41b6b71b,0x22112332828ed2df,0x77e2750056116233,0x227d1df9b3e27272,0x2227272224d1df6b,0x1123328288b28b33,0x6bff2df26b333222,0xb7e26b2b006bcb11,0xf7228d1df1b22724,0x226b28b222822208,0x26b22b6b6b2e22b2,0x70080078582b1172,0x7000756116a33755,0xe71b727b27227755,0x7726b72b72882221,0x8eb116b2b27272b2,0x36ba222332338b8a,0x6ba11a3f3dfa6b33,0x27b223c6bf04df00,0x6b4b79b6b9beb27b,0x26b8886b271b1b77,0xb6b29b3cdc9b228b,0xb0076b26b26b2b26,0x78b85867769b007e,0x1a4df0752520088b,0x2727b271b7775570,0x7888723e76b2b29b,0x11242e76b71b78b2,0x8285005611623322,0x247c4df29b332332,0x1b4b22729b1e275e,0x29b26b282228b222,0x119b233221122242,0xf29b22242b002bcb,0x3b1e20d1df221d4d,0x72b2b4b2271e26b2,0x2b29b3e2421b22,0x566cdb62b002b2b,0xd4df1bdb1b1b4450,0xb1b2b21b27b1b2b2,0xc1b71b4bf21b20e2,0x1b76b74b1b4b71ba,0xb4e077828241b41e,0x110b0b0011ab1010,0xd4df000200080001,0x3f103e13c4df000c,0x158f0101010101b,0x5f0101010101e101,0xc11b12101001015,0x1b2420b9f5e0141,0x3df100663df0055b,0x14b100873df001c8,0xf2003b3b1e0ad7b0,0xb0c2e04cc6b0083d,0x1ba6f05b1e00c5b7,0xb1b5b5b5e1df7b5b,0xe06b0040005b3e01,0xb0be3df00030334,0x4e00b0b0010ab100,0x6fe0cc008b21e088,0x2f5e06b440c1e1b1,0xbd2f5b11b441b0c,0x8f011b3f0510b00b,0x990bd2f614b10b04,0xdf08e1df07b03b09,0x614b0519991e17e1,0xb14b4b17b13b154b,0x3b12b10101e1b6f4,0x610161c5f16e1df1,0x603b06161610e3b1,0xb2b0c11df69e1df0,0xe09997e01e93b2b3,0x606fe052e099905d,0x3b1b055e02e63b3b,0xdf373df04f5b03b4,0x58f055b7d00b3,0x7b07f1df7b0d83df,0xbc7b03bbc099974f,0x47d0193df3f1df40,0x5bce1df005b2f1df,0xdf055b7b4b5b4b7b,0xb5ee1dfde1df05f1,0xe1df7b3b4f1df3b5,0xb02b2e04b07b999f,0x4b007b0400f1df03,0x2b4b447b7b3b3b7b,0xd11df43bf0403b0,0xf404df3e03b43b2b,0xf009e3dfa1e0d74d,0x1034df1000330355,0x14df0202b0110da0,0x6e1df00090906b08,0x61160400f1df0110,0x1df298f0ae1df2e0,0xb00111b22b0e3baf,0xbae0f11df0140102,0x1b0001b3e0ab4,0x5e0c84df000d84df,0xb606fe074fae0d2f,0xd2f6461b1b6d2f1,0xe01b441b0221df5e,0x2c5066008f4df65,0x95506040401b0700,0x6151010041e09090,0x51e023b3b22c051,0xf85f009f4dfa1f6e,0x1b01b02c4000c84d,0x42e07e1df1e04000,0x2f1df40909095,0x92c4090901616101,0xfc7e023b3b204000,0xd84df91f00af4df,0xcc4043e01b01b00,0x3f1df42e08e1df,0xf1df409090904f40,0x4000161600101b,0xe03b23b292c40909,0x5f4df8e09c9c00f,0x9e1df5e090900900,0xee090094e03bf3e0,0x41b3e06c440c1e1b,0xe01e13e02c2e01b4,0x1b0001110b4b1,0x4df000af4df0001b,0x1e10014b103e19f,0xe101017f1df01010,0x101010101010101,0xf5e01410c11b11b1,0xeb004551b441b0c9,0x1b77450059001e6,0x5441e50055566440,0x454577f555665040,0x3068f4555054000,0x1417b0b6ae3dfeb3,0x87b24559090550b6,0xe0cc494900027b84,0x500eaf5bcc061,0x40002df5b05b05b5,0x7b02b2e0a1f06cc0,0x7b67b65005040eb0,0xf5fcf050505eb646,0x30302e27b442b077,0x90820b212120b222,0x3af2229290002290,0x220002022c0f222,0x202220005004b22,0xe02022020402df22,0x1e25005020202022,0xe2050502024b64b6,0x5e3df005a001101,0xb1e00da01134df10,0xb0514df200624dfb,0xcaa0c043e0614df6,0xbba1b702df0a1e00,0xa1e01b1baa802df,0x3e09090006b00400,0xb0b0010ab1000b,0xb4df008b21e0884e,0x6b440c1e1b16fe0f,0x1111b441b0e8f5e0,0xf10111010482df10,0xb01e10b1019919b3,0xe72df0203b0110b0,0x9f113331e1d72df0,0xf141212b1010111d,0x2df111004e1e22d,0xb0b01112af02b11b,0x1e10b304e10b0b00,0x2df020bb0330b0b0,0x113332e1e82df0f8,0x121bb1d22df01100,0x13a3330333101f14,0x1e1f70df10f9f0a,0x70110b0b01e10b1,0xe1592df0692df01b,0xc141211b101e1332,0x101e119f11101e10,0xdf1f02df11150166,0x1e10b164e10109a2,0xcb4b4bcb110b0bbd,0x32e16b21f2a2df6b,0xb1c22df511002e13,0xd1d02df11166121c,0x4fe02df4111cb11b,0x100110113df303e,0x6e307e35e0333001,0x101010101e1532df,0x1616161210101010,0x110030372725e0,0xf0022e0333001010,0xd12df0ce3000303d,0x1010101e1e3f3e3,0x1f12b12101010101,0x2b24201af5e01410,0x1e0cc3df573df1e0,0x990958f00863df5b,0xb011ad7b014b12e0,0x683df283df00203,0x16033004f73df6b0,0xf2612df05bf2e061,0x22b2b332df2b812d,0x10140102b1e0111b,0x31e0a7f00712df01,0x330efe03333e0933,0x55e05e65e052e03,0x54dfa2e01107471b,0x234df100305a1e02,0xdf0020bb0330da01,0x14df6b00124df914,0x611634033010106,0x2dfbba2312df0a2e,0xe303a3a331b2aa43,0x21df03334333a3a2,0xfa0a63df00055f0f,0xf0164df104df14,0xf12dfa0722dfa05a,0xf408cbb0bb8c0333,0xdf400f0f34df322d,0x2df0a0012df0a022,0x712df02b0bb2e0b0,0xdf0522df052ea040,0x22dfbba5212df112,0x19f00a33338fbba4,0x2df44abba122dfa,0xf4622df0402b0bbd,0xabbdae0dc44bb07c,0x4df0001b0001b3e0,0xbd5e0a84df000b8,0xd1b65e0f12df0bfe,0xdf5e0bd6461b1b6b,0x101e11b441b0331,0x110b10bd1011101,0x84df0094df01b01b,0x111a1110313ae1f,0x301410c11b11b101,0x1df01410c11b1213,0x43]) (by decide +kernel)
def n40_d8_4 := decStates xRoots6 wBank 10 48 [0x708c052fc08014bf,0xa5f80a3f81e0297,0x14bf0dc052fc120,0x29760380a5b83c,0x7c641fc08190bf0f,0x18545fa6c3f8743,0x4080a8bf0002a2fc,0x78115697e0785457,0x3f128771287f4dc7,0x17e108205f826081,0x2fc27040bf14010,0x205f8000817e0182,0x40bf0201027cd10,0x6080fe078205f810,0x5c1e040bf0dc102f,0x1c0fe4c0fe038205,0x132f8d81fd391fd,0x265f8220997e07,0x704cbf020132fc0,0x221097e0028a5f8,0x20212fc00084bf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_4 : LevelN true n40_T 8 n40_d8_4 := n40_g8 (decHints n40_P 3166 [0xf506600bf4df65e0,0x40401b07000cc4d,0x41e030303550101,0x1e0254290f051615,0xcf4dff84df6e05,0xd4df4000a84df76f,0x11e040001b01b0d,0x2df4030303544e01,0xf40303016160002,0xb40021b420400039,0xb0b1b1e10b161e11,0x102881b88b21b110,0xdf1bbb4df11b3e10,0xe167e1eb4df1b9d4,0x122df31313e12df4,0x1b1b1bd1e12111b1,0x3f1b01011032df15,0x141232df1b09f168,0x10b030300919100,0x3330b0b0011ab1,0xdd4df000200080,0x10101e11e3fb4df0,0xf7e302e310101010,0x616161210101e3e3,0x5e01b242090f5e01,0xdfcd00df4df094df,0x43e01b01b000b84,0x1912df4000fb4df4,0xf4000322df44e010,0x400016163030314,0x2421b4390f403030,0xb41e10b161e1001b,0x101e4cb44b4110b0,0x161e11c4df143e10,0x31313a22df111411,0xcb1120115441e141,0x44b4b47777b22416,0x48b248884222ac74,0xc4df444be4df44,0xb2c4df4408088404,0x4141b12df42b1b2,0x22df4a441b2b7227,0x416161b09f34343b,0xe02241b424205054,0x3f4df8e09c9cd,0x622df0bfe0303003,0x440c1e1b030034e0,0xe01b441b3e0e02df,0xbbd4e01e100090f2,0x1b0001b0001110,0xe1cf4df000df4df0,0x2e1010101010105,0x1722df0101001e10,0x10c11b11b1010010,0x41b441b087f5e014,0x50053001e6559b00,0x555040544001b774,0x1df555665441e500,0x68f40540004545a3,0xb6555963df9b9090,0x553030550b6141a0,0x3430002bb848bb24,0xa32df061e0fb4df4,0x60409b02b0bb2e0,0x45fa0a0a5000500a,0x2df65005b32df040,0x505059b646bb6d3,0x44bb0a31df5f32df,0x2120b3e29090229b,0x3000223030820b21,0x2254f22253f22232,0x20202022e02021e0,0x202220005002020,0x250052020542df22,0x5050202cb6cb61e,0xb333009191001e2,0x1ab1ab10bab330b3,0x80003330b0ab1,0xb4df000ed4df0002,0x101010101e11e33,0x1ab110ab00fe3101,0x1ab1ab1ab1abab1,0x1b2420c31df5e02,0xdf5b1e0dc3df8d1e,0x11009909bc00763,0x2000ad7b014b100,0xb4b62e046b0383df,0x3e01e2823b21e064,0x200023b07b040002,0x1e0e74dfbb2e0110,0x33038c008e3dfa,0x20000da01334df10,0xb6043e06b0a14df0,0x1e282bb21e06bb4,0x2cb0cb0400021e,0x6600ef4df67e020,0xe070705000ad4df5,0x288205660556655,0x23b2228b2050052e,0xb28b8b0b2cb2228b,0x8b8b88b8b0b0b8b8,0xe28b8b20f4df8b28,0x3b23b23b3b23b3b1,0xb2cb623b23b28282,0xb82828821b2624b4,0x64b6634f4b62cb2c,0x4b4b64b34f62224b,0x81b61b62e865f858,0x4df676700470041e,0x705550058571e6ff,0x1b724251b7242574,0x41e5722555665665,0x91910074554555,0xb0011ab1010b05e3,0x200080003330b0,0xe30b4df000fd4df0,0x1010101010101e11,0x181210014b000fe3,0xd31df2e081e01717,0x311e091910082820,0x11ab1ab10bab0031,0xb00b0001110b0ab,0x4df0000e4df00020,0x10110011005e1fa,0x110011002e10101,0x134f0abab1010101,0xb1ab1abab11abab1,0xdf0008000801ab1a,0x1e800e31df000052,0xab1ab1ab01100110,0xdf0252df0808034f,0x13b13b18185e1152,0xe0df1f42df18182e,0xe81ab1ab1ab1ab11,0x11e0682df4d01101,0xb110b011009901,0x2b1b8e0660203b00,0x2e06006b446b1b2b,0x4d01104af0002b2b,0x300110111e0492df,0x202b0000b110b03,0x1b2b2b1b4e061e06,0x2b2b00066b446b,0x11001109c5036f0,0x70000b11010b0b0,0x51b51b5057e0501b,0xd661b00051e00c54,0xb00b0b6b11050004,0x116beb116b1150b0,0xb0b0b6b1116b0b9b,0x6b66cb6b4b6b9c6,0x6b5449b006beb0,0x6b81f1be52df56b0,0xf4d4d11f9b6b661b,0x91e06b66b6464611,0xf009990055b09909,0x7b1100110663d,0x6b4d62e046b0203b,0x6b1b652df06b2e06,0x1b1b6b6b162df2b,0x1106b3e040002b3e,0x333005a0330332e0,0x2b000a1105e3df00,0x66b4d6045e06b020,0xb6b1b552df06b2e0,0xe01b1b6b6b262df2,0x6ba52df040002b1,0x11001106b2b6b00,0xb01b0000b606112e,0xe06b0c1b1bde0601,0x1df0005640c1e1b1,0x1e519fe095be054,0x6ae01e50501e61e,0xde01b0708a4df006,0x454566f051e65665,0x7b111b7471b551e0,0xb1b1111b0b2b111b,0x21b8881b21b1b0b0,0xd1b110111b01b08b,0x2b1b2b2b66d94df4,0x2b2b1b2b2b02b02b,0x1b02b02b0952df4d,0xb4d11f0e1b61b61b,0x1b050062df4d51b1,0xb1b81f660af61b60,0x32e09090006b446,0x3e00b010100b0003,0x1b616fe050020008,0x1b66f7e06b6461b6,0xf114740df1141b44,0x44b4440b110b6e3d,0x2df040740df2e6cb,0xb4646040c52df4a5,0xdc441b0505464646,0x44b72b2247b22466,0xda4df44772882447,0x4040852df42b1b2b,0x4059f42b42b1b2b0,0x7474d6461b81f040,0x4441b4441b05054,0x90008a4df3e09cee,0x6b440c1e1b12fe0,0x66f2e01b441b3e,0x1e10b05e30091910,0x200080003330b0,0x1e11e35000dd4df0,0xfce3101010101010,0x11b1210101e3362d,0x420a41df5e01410c,0x31311e09191001b2,0x1110bab1e10bab00,0xb00b00020008000,0x10101010105e150,0xb1010101010102e1,0x1ab1ab1ab11ab11a,0xb0b41df5e01b01ab,0x32e09090001b441,0x3e00b010100b0003,0xe050008b00020008,0x7471b2e81e04b13f,0x80c41df2e081e04b,0x3dfeb92923af6b1e,0x3df9b323253f6b16,0x850b616b1cb0b67d,0xe21e8b028501b01b,0x26b2e21b252cb266,0xb2e21b252cb262eb,0x522e0df9b2f62df6,0x26b6cb628b8b2566,0xb221b551b5528b8b,0xb1310b30b118b228,0xb3e1999113131110,0x10b1999153df5e13,0xf04fe1b3f1e10b2e,0xb022e124f9e1772d,0xb20e41df0872df03,0x31501e1003e13b23,0xe3df121710101e13,0x2df019191fd3df11,0x10b110b1004e1967,0x611011060603b021,0x1384df504df3e160,0x101e13315d3dfa1e,0xb14df121cb1e04df,0xe1772df1191916b1,0xd1e10b1e5f6e1df4,0xe3b2d260060b0b0,0x1cbb02df111cb2cb,0xf00fb66cb11e5f11,0xb4df6fb151006d3d,0xb771b50055561615,0x6cc872df6b446b1,0x6669eaf65b969660,0x6fb10b10b1a32df1,0xc72df00023b3b266,0x1b394df06c9e0606,0x1594df446c1b2b2b,0x694df06c10100010,0x90909e1df4e0600,0xb00b2b2b09c10100,0x1e0c72df01010b10,0xf110ba2e1063b002,0xf11d24df01e11d3d,0x4dfbb11b04dfa04d,0x4df6b1c04df21172,0xdfa0d1a2e1a3e1d0,0xbbaa4bbbaafba982,0xe1a11a111aa111cb,0x310b00b1110b00b4,0xf121715011001133,0x1e10b301e101f101,0x106060602330b0b0,0xba0b4e16061302e3,0x10133310ba0b1110,0x14df1121bb1904df,0x1d04df6b11224dfc,0x60b0ba1e10b3a32e,0x33cb2aa4bbba2600,0xfba13a333aa1e31,0xdf6fb1510066a1f0,0x71b50055561617b4,0x61a1f166b446b1b7,0x6fb10b10b3a36600,0x6d82df000264b266,0]) (by decide +kernel)
def n40_d8_5 := decStates xRoots6 wBank 10 48 [0x7000502fc07084bf,0x7e000cc5f80e2817,0x2fc1109cbf020662,0x65f8101397e0004e,0x307b01c4c2fc0709,0x19b65f80e261762,0x4080f8bf0003e2f4,0x38fe1a8fe0006a5f,0x3f00c5d2fc7f1fd4,0xfe000285f83c2e9,0x500c3f2fc8e1fc14,0x5e0407e5f8001f97,0x2bc00060bf0783f2,0x24d8fa0c0de00030,0x7403068bf0381a2f,0x5f8100d17e060345,0x4831fcb71f41e068,0x78fe0183e5f9b23f,0x7f00c1d2fc6f1fc1,0x58578061617e0e8,0x2c1bc03]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_5 : LevelN true n40_T 8 n40_d8_5 := n40_g8 (decHints n40_P 3487 [0xb194df06c5e061e0,0x101f446c1b2b2b1,0x294df06c1010001,0xb09c3033e0610100,0xf01010b10b00b2b2,0xe1062b0021e0d82d,0xfa1e1484df604df5,0x4d3df11333113d3d,0x1d14df121cb1a111,0xd1e10b192f5e16b,0x74b72d1b50050b0b,0x11cb19f2e1cb1bcb,0xe010dcb101e192f1,0xc5451b51b59c057,0x12e01012e011f05,0xb00b6c661b00051,0x7001b1e0501010b1,0x1aca1e1acbb5e105,0x14df1212b101e133,0xb110b1bb5e16b1e,0x111e282bb261b1b6,0x21e1bb1e18c21bb1,0x7001b7001b22d22b,0x5556161ac6715167,0xb17b167471b66500,0x10b10b71b1bb1671,0x1b6226888621e676,0x1005e11b7661b666,0x5511002e1331551e,0xb110b161e1612171,0x63a2df6cb64b6110,0xdf6111611616116b,0xb3310b30b4e16c92,0x1d3df11333110ba0,0x704df11e24df01e1,0xb3e1a121cb1804df,0xdf60b0b6b1e10b16,0x6b4b4b6b6b66b1a2,0xcbd02df111cbcb6b,0xb111cb110d16b111,0x6beb006b6bd92df6,0x10b60b151649b00,0x2a4df06b50b50b1,0x1eb16661b771b556,0x10b60b1610b19b16,0x6cb64b2e6466fb66,0x6c6c006c666b66b,0x6c0009c5442d3df0,0xe61b6c9d1b884df5,0xdfc92df16c10e6c2,0xa2dfe6fd92dfe02,0x69c6c6c1e9c121f1,0x16c10b10b9c0b464,0x4bcb4bcb0e6b66b6,0x9c1e1b9c00cce066,0x4e01014e00b06654,0xc1e1b2e09c00c101,0xf1e01019c066c440,0x1061b001b1e06a2d,0xb1ab1abab1abab6e,0x1b10101e1ab1ab1a,0x1b101014b14b12b1,0x16e0df15a2df12b1,0x52f07a2df01b01b,0xe1b9cae04b1b4b1b,0xfe00b09c00c446c1,0x10001ee01000103,0x1b441b4e08a2df3e,0x5b1052f01b2e01b0,0x114b2e1353df111c,0xdf011983df011ad1,0xe73df2113b211d73,0xf15b331115b1c1c1,0xdf25b21e01e1ea2d,0x5b111202e11e2fa2,0xf3e3534df331c331,0x44df338c5e3734d,0x101e1911c911c333,0x119b11c11c121210,0xc21b2df009b880df,0x332b2df29b4b2df3,0x9b1cb12101880df3,0xf09b02b021880df1,0xfb2e09b23c20251d,0x303ab4df4030360,0xe06b0401b072e055,0x7b17b09b30309092,0x9b1e023b3b209b1,0x331c330faeb911aa,0xb2eb00aa2dfa11aa,0xb2dfa5b31c1323ce,0x1cdb2dfa1c1ca11c,0x117b7e0dfeb1c6ba,0x7beb29b2df00eb7b,0x1bb2df2eb7b2c2df,0xc2df012df1c2df1,0x2df5b1ebeb1ab2df,0x1c1c91915c5b1ccb,0xe055b0b7b1e10b5b,0x312285b87b225eb1,0x11eb2df131c95b91,0x5b121210101e11c1,0x101e11c15b1fb2df,0xb17e0df11c121210,0x217b17b17b121017,0x7b20651df0eb07b0,0x10b22291912e27b2,0x9131221e0520b21e,0x80f2224c2df23292,0x210101e121112122,0x210102e121221212,0x17b21215c2df2121,0x217b17b11211210,0x912e01e202b02b02,0x1310b01e10b00091,0x2000800030909,0x101584df0001e4df,0x1001672df1011011,0x1016c2df01010010,0x1010101010101e10,0xf5e0161616121010,0xb13137b27b20851d,0x53df5b1313fc3df9,0x4e1d53df1199911a,0x11783df9b1121210,0xb3331119bc73df6b,0x9b21e01e18c2df19,0x11202e11e2bc2df2,0x2727274e201e19b1,0xf084df22ce4df43e,0xf72323882323184d,0x1219c2df7222284d,0x3ac2df7222722212,0x2205051616273232,0x3df11aa2df227272,0xdf333ad2dfa000b5,0x2aaa11a104dfa7d2,0x2d2df350f0323c3c,0xb2df3d2df09b2df0,0x9fd3fae1df4d2df1,0x2df0a055a6fbfb62,0x7cd2df79d2df2b70,0xfa001d2df2b0d2df,0xf212df112dfaad2d,0xfbd2df0fc2df6d2d,0x59090556b6baa0d3,0xdf553035055c53df,0x515150b5164df254,0x3025858521e50b,0xf005006061e03555,0x4f05d2df0702b098,0x312df05050060606,0x29f08d2df0702b05,0x5505055e65600550,0x5572b72b552df050,0x5853030851b59090,0x302220b515150b,0x1b5551b555328b8b,0x2b02022e06061e0,0x201b0050060602b,0xb8b2500502b02b02,0x505208b0221e628,0xd3df9b13138b28b2,0x9911553df5b13130,0x1114b2e1653df119,0x9b6b19b1210101ad,0x2823b21e02e13311,0x23e19b111202e11e,0xdf753df4e323b19b,0x4df5e3d34df33853,0x33144df338c2e383,0x10102e1ab2df1bb3,0x11acbb1db19b1212,0xfc2df00bbac680df,0x8c28bb881e2dfbb2,0x1cb12101680df333,0xdb09b02b021db19b,0x9b8c22e2df3c20,0xfb1e0953df000cc0,0xdf403036600005df,0x401b2e0550303db4,0x30300710106b0,0xb209b1f0f19b09b7,0x9b09b1e0221b8889,0x8b28b23b3b8b221b,0x8b24b4b8b8b288b2,0x8b28b8b28b28b20e,0x23b1e288b8bc74df,0x823b23b23b23b23b,0xb4b24b24b4b82828,0x29b22e2df9b21b22,0x828825e2df85d85d,0x9b4b4b9b4b1b1b4b,0xe21e81bdb1b9b1e8,0x33238c228bb22111,0x20da21434df1222,0x2bb7e2323c3222b0,0x2b1b1bbbcbbbcbbb,0x1df2a4f2df2bb222,0x8c1e28c22bb222ac,0x22b2b22acb22bb22,0xdfbb1e26b2fe2df2,0x8c228c28b24df4f2,0xce2dfa20f2dfcb22,0xa6b2fe2df22b22b2,0x22bb2dfeb229e2df,0x2a22b2df22ae2df2,0xa2eb26b22b22b2cb,0xcbacba5afa94f49f,0xba1b2bde2dfa5afa,0x2a2221d2df0d2df1,0x22238fa1f2df2a2a,0xba2ba2249fa2f2df,0x6b6af2b6b6bacbac,0x28b28b8b28b8b6e2,0xb70df1e28b28b28b,0x2be2df21b22b2cb2,0x21b22b2cb2cb233f,0xb1b5af294f2ee2df,0x2dfcb5afcb5afcb1,0x8fe31ba51df1b3f,0x3b13b121210101e1,0xabab1ab1970dfab1,0xdf08021ab1ab1ab1,0xb1df28820b7f05f2,0xcee3933933313386,0xf5e121105e13331,0xde1bf2df112ce17,0xb19939913131e25e,0x1353df11999111c5,0x773df011a83df05e,0xb3331116b1c12121,0x6b21e01e1af2df16,0xf2df1e11e2203df2,0x120116b11120111b,0x3cb2e323e3006b1e,0x2e1221228c2e325e,0x2112121212121010,0x2403df2233321e02,0x1cb1121121012b22,0x1e202b02b02021cb,0xb4df4030360fb4e0,0x3a4df000550303f,0x10006b01b070500,0x3b32df403030001,0x6b1f0f16b41e02b0,0xb2b06b1e026b2b20,0x4f4df422724b4e26,0x82228b227e3df722,0xc2e2b74df7c23c22,0x1e24212121ef2df7,0x23103df7c242225d,0xe2b1cb1cb2cb323,0xe3226b26b22202b0,0x3b121210101e102f,0x14b18121014b13b1,0x1df0703df080214b,0x924c2df6b82820e5,0x323286b243dfeb92,0xbdb16b1cb0b6b89b,0xb325db01b01b56b0,0xcb2b70df4e2321e8,0xb2eb26b2e21b22b2,0xf6b2e21b22b2cb2c,0xdf2de0df9b2f03d,0x6b28b8b2cb1b1bd8,0xdf6b28b8b26bdbcb,0x8b221b8bfdb1b013,0x3032e09090008b22,0xe0300b010100b000,0xe050020008000334,0x6313df62b62b61af,0xb2b6b0161df7e06b,0x5c910f5b9b3116b2,0x13df7b117b0e5b99,0x95c1923b3b29b004,0x15b1a13dfa5b5c9b,0x3df009ba11aea2df,0x9b9b023df3d9b281,0x13df9b5b11913df2,0x13dfce1df5c5c5bb,0x3df7b7b19b5c15cc,0xc91915ca6b6b9bd1,0xe10ba1ca13dfa5c5,0xbb2259b1e05a0ba1,0xc195c3a3191228a8,0x121210102e15c115,0xf111590df115c15c,0x2df101e13df0590d,0xf1a1f13dfa12128c,0x1a1a1a12101aaf2d,0xd20461df09b02b02,0x10b3e09191009b23,0x903031910b01e,0x2e4df00020008,0x102e101101ec3df,0x11161101010101,0x1123df0101001010,0x161616121010010,0x2b22b20561df5e,0xf5b923df9992c5b0,0xe53df11413df373d,0x23b3b25b5b7b117b,0x623df2c43f92c09,0x555b6fbfb6813df0,0xf7b23df2ba6f05b0,0x23df2b423df7d23d,0x5b2c5b2c723df005,0xc823dfee1dfde1df,0x5bfa23df043f2c02,0x590950556b6b7b7b,0xf53030550b3df2c5,0xe50b515150b5f53d,0x9555009025858521,0x52c0505006061e0,0x60602c02c0702b,0xdf0702b0612df005,0xe65600550a4f0c23,0xb652df0505505055,0x929bc2283b272b72,0xd7b214b122211229,0x27b923b9227b002a,0xb2222b1b1b2e7b2e,0x227b2e23b23b3b23,0x3b3e27b22bc1e2bc,0xe3b23b223b3b223b,0xdf7b3e2bc22bc281,0xb27b2233df7b2433,0xb44f61f5b7b23b27,0x913df9b1e2033df5,0xb4b5b4b7b390df5b,0xb2b333df5b390df7,0x2523df423df1b5b1,0x25b44f222133df1e,0xfe1df5b44f25b25b,0x27b2261f5b44f222,0xb29b26b22b22b24b,0xb6b7b4b7b4b7b2b7,0x28b8b6e26bc7f2b6,0x8b28b28b28b28b8b,0xf21b22b24b24b1e2,0x22b24b2cb244f244,0xdf2d8f2533df21b,0xf4b390df4b1b1b39,0x1df1b633df4b390d,0x1b76]) (by decide +kernel)
def n40_d8_6 := decStates xRoots6 wBank 10 48 [0x7ab87f3147f4e87f,0x7a5f81c1e97f578f,0xf47f0003d2fc030,0x20001c5f8060717c,0x7c08038bf0000e2f,0x3f8843f0843f9a63,0x48c1fc03230bf350,0x780e1896e000625f,0x7f1a47fac07f2587,0x765f0075897e408,0xecbf0003b2fc03,0x180197e088065f81,0x2fc032fc0000cbf0,0x6040065f8640197e,0x7c3000cbf1ec032f,0x5f8700197e2f8065,0x7f024032bc0700c,0x70fe020fc020fe98,0x311fc2f1f82f1fc4,0x503f2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_6 : LevelN true n40_T 8 n40_d8_6 := n40_g8 (decHints n40_P 3211 [0xb0003032e0909000,0x994e0900b010100,0x61afe05002000800,0xe06b6740df62b62b,0x16b2b2b6b0861df7,0x1913131913191913,0x1121110110b2e10b,0x3df1113e4df11121,0x1311e25e024fe106,0xb19131319131919,0xe16f4df01e10b2e1,0x121112111143df01,0xe01e25e022fe11c1,0x201110b01e10b4,0x5e1005000500080,0x102e10101010101,0x6121010101010101,0x1a7272055e016161,0x1e15c1aeb2df1a5c,0x107e11e23b2a21e0,0x15b27e1a1e121210,0x5bfb2df5b5b3111a,0x33df005b7b115b5c,0xf33df25b0e3b5b2c,0x5b1643df10e5b111,0xdf005ba11aa13dfa,0xb5b443df7b5b2623,0xb1c1c5b11033df25,0x111ca15b1c11c5b5,0xf00aa11af13dfaa9,0x2aa824dfbba2d33d,0xdfa5b1ca1e1043df,0xaa11aaa1ca1cb2,0xaa543dfbba22d2df,0xb1bbaa9b119e2df2,0x3dfa1ccb2df5b1a6,0x5a0ba1e10ba5ca1,0x43dfbb225b33df1e,0xe18b2e33df28a883,0xe15b15b121210108,0x1a1a1a121210102,0x6b07b021a1a1a121,0xf315b7b27b2075f0,0x19993110f5b3473d,0xc2158f0093df101e,0xb293df115bbc121b,0x13c43df15b1110f5,0xb7b1e15bb13df9b3,0xb43df3b2723df005,0x33df23b3b253df3b,0xb121210101e19991,0xbbf2df19b1a43df9,0x217b17b13b121017,0x3b20d61df09b03b0,0x5ca19191ca1333b2,0x121210101e131919,0x2dfa19191e1a111a,0x13a19b21e13e39eb,0x1331e23b2a21e01e,0xe3a3332323030313,0x1e19130fa91c91a3,0x18c2155f0934df10,0x30fa244df11a8c12,0x91db2df1c1c91a11,0x210101772df11c11,0x43df1c16c1df21c1,0xdf00aa11a1c11c1a,0x2df2af43dfbb23d2,0xa1a1a12101a333ae,0x20f61df0eb02b021,0x5500fb061e0eb23c,0x1b1e010168f40101,0x872df3e0406b070,0xeb303009b2b0909,0xb3b2071f124f124f,0x2e391e3071f1e023,0x10111010b2e10b19,0x91911c1112111211,0x353df112be13e311,0x31e25e09e1de31e1,0x10b2e10b192e391e,0x1119191211101110,0x5e31160f111553df,0x21112111011106e1,0x1123f111653df111,0xe09e11e3753dfae3,0x1210101e11e31e25,0xfae3103f1453df12,0x2101c80df1e3853d,0x1c80df1c80df18b1,0x209cf0953df08b02,0xb192e391e38b28b,0x121119191010b2e1,0x1f111a53df111211,0x1125e104e13e3114,0xe09e1de31e1d53df,0x2df5b5b0001e25,0x2c5b7b115b9b115b,0xa33df25b0e3b5b2,0x65b7b69b000e5b00,0xb5b555b0363df05b,0x33df7b5b7263df75,0x7b5b5beb9b5b003,0x55cc556b6b05b6b,0x15150b5223df5303,0x25585885521e50b5,0xb05050006064e08b,0x2e060605b05b0705,0x6500509b06b0702b,0x55463df0505055e,0xdf1e05a00072b76b,0x23df003332e05aa2,0xf06b02b0211011a1,0xb2f10010090900b0,0x2504d2df2e061160,0x112b22b0e3b563df,0x9af01b2f0102b00,0x7fe0463df6e09c7e,0xc61b62b6de090090,0x2b1b2b1b3e06c66,0x100b0003034e052e,0x2092e0900b010,0xdf03fe0909050008,0x1b7b7b1b06fe0663,0xdf5e0eb7b740df7b,0x33e07b1b7b1b0471,0x900b010100b00030,0x3df00090902092e0,0xe0201fe0f2f00076,0x4b74b72223b220af,0x91912e01e25e0,0x913130900b01e10b,0x863df000800020,0x1e10111010032f0,0x2e1010101010001,0x101a63df01010101,0x17b17b17b1210100,0x37b27b20571df5e0,0x10b2e10b192e391e,0x1112111219101119,0x3e31112f111b63df,0x1c63df1122e107e1,0x9e11e3d63dfae31e,0x9c1df2283b2e25e0,0x222b0027b1122112,0xb5b2e25b3b3b244f,0x23b2b1b1b5b7b5b7,0x3b225b1e25b6e23b,0x222bc283bbc283b8,0xbc23b3b23b23b23b,0xb3bbc20e3b29993b,0x5b7b5bc13df225b3,0x3b2823df5b2b5b7b,0xb27b999bc283b83b,0x2f63df2e22b22b24,0xe3b24b7b2b7b2db,0x3b3b24b7b4b7b4b2,0x23b23b22bdb2bdc2,0x8c223ba1e23bbb3e,0x112b002a11223323,0x12212292926b23c2,0xb7b11bb2bb2f63df,0x2111e282bb22b00b,0x1b77111bb2122bb,0xb43b25261bfb62b0,0xb0050053b53b2423,0xc077095b95b6b441,0xf17b17b1bb1bb2bd,0xb00028821bdb1ba1,0xf3e0505b0a0f0db1,0xd13df3330050413d,0x3df2e06116e13df0,0x2e3df7673df250a2,0xdf009090112b22b7,0x1a0f0102b1e096c2,0x6b03b02110117b00,0x2dbaaf0100108af0,0x2df25b684df28d1e,0x2ba11a2331e24c,0xbc22111e2823b22b,0xdb21222b22292929,0x2112b0027b112221,0xf122127b6b2483df,0x1ca5b1c6b112973d,0xb3336ba919331939,0xf006ba11af13dfa6,0x6b924df3c6b2c23d,0x91c95b11533df26b,0xdf9b1c9fb2df6b5b,0x63df0f1df0e1ca43,0x17b5c6b16b1c11cf,0xb6b25d2df006b7b1,0xf9b11be2df26b0e3,0x6b6b19b973df712d,0x31643df15b19b001,0x9b21e01e15c15c13,0x43df1e11e2784df2,0x191919473df1e1c,0x2e16b102e19b1112,0x2db95c1912121010,0x28d22264b4b62002,0x52223af25b5c4df,0x9222001e2823b250,0x222b29402df2292,0xb7b17b1212120db2,0x6b2583df2003b27,0x6bfb69b006b44022,0xb5909000949555b6,0x6b1b556b04a4df06,0x633df1b6b7f94df7,0xdf45b9495b9b9b00,0x6b0440ebdc449002,0x2c6b17b17b0019b1,0x406b6b00023b3b2,0x3df05b0c6c6c0c2e,0x183df1b502c1e036,0x1b1b2b2b6c4df2b,0x97d0090905f1df5e,0xb07b1011e040002b,0x903b0206b001017,0x5b1e02e13311492c,0xf19b331331b63df1,0x1e20d4df29b2e23d,0x91919c63df1102e1,0x2e19b1e101141112,0xe26b19b16b121210,0xb1b1b6b4b6b4b6b2,0xb2929823b9292222,0xdf2292922b6e2823,0x12121226b1e299c1,0xb22202b027b7b17b,0xe02e133114223b23,0xc111e2de4df29b21,0x1114111201115c15,0x5e16b191919473df,0xe0415c2112011000,0x463df06b66c6c62,0xee4df2b883df1b2e,0x2c02c001b1b2b2b,0x9090040002b3bf3e,0x960df1012e097d00,0x6b04b0101ad07b0,0xb63f3b02c3b0021e,0xb784df9b443df5b3,0xb5b023df9bfa2df5,0xf5b4b7b4b5b4b7b4,0x5b6c4df183df263d,0xbd23dfb23df5e1df,0x43df1e3b8b3b44f3,0x3f8e3b4f1df9e3bb,0x3df7b4b9b7b3b3b6,0xb1e3b9b812df9b67,0xb4b7b4b7b6b9b9b6,0xb1e3b6b7b4b7b1e3,0x21e3b6bb5f883df6,0xb212120b2223233e,0x2229293e20202520,0x21bbe2928222928b,0x2b1b1b7bee2b4fae,0x24b7b4b7b2223b22,0x5551e21b2b1b2b1e,0x513df3030943df5b,0xb615b17b0b6713df,0xb87b25b559090550,0x90002c2c95b27b85,0x3b2df02c0d43df0,0x60972df5b2c0662c,0x3df5b5004f02c050,0xb2c07c1df5b2c007,0xc084f5b2c0373df5,0xdf07b02b2e0fc062,0x67b650050f8f0c93,0x5050505fc6fc67b,0x3df743df7b2b7b2b,0x3df6613df0b2df5a,0xf504f2c56572df6a,0xdf5c1dfca3dfe63d,0xb1f1b3df373dff23,0xf56b82df7a3df62c,0xf0a3df5a12df8a3d,0xdf0e2dfcc1dfda3d,0xcf2df39f2b3df1a3,0x992df6ea3df65665,0x3df5b92df63b3df6,0xf54b3df5842df5fa,0xdf5b3df9a3df752d,0x1c5b5ce0f5bdd7b1,0xb1e10b5b5c5c9191,0x25323df1e055b0b7,0x135c95b2285b87b2,0xe15c111e43df1913,0x3df219f1df05c101,0x3f5b5c15b5c12117,0xdf9b121210102e17,0x17bdf2df15c19b3,0x7b0217b17b17b121,0x7b27b20d71df09b0,0xb2e10b192e391e3,0x1121112111011101,0x6e15e3915c11191,0xf111211121110111,0xfae31107f111473d,0x1e25e09e11e30c3d,0xdf121210101e11e3,0x1c3dfae31d1f1473,0x1cb12101580df1e3,0x2b021580df1580df,0xc3df202bf02c3df0,0x3033e00d1df23,0x92e0900b010100b,0x905000900080002,0xb03fe00cf5e01bee,0x6c7b6c7b1b7b7b1,0xe89e3b7b1b7b1b5e,0xdf6c3df1e4b2e3b2,0x1e89c2dfb12df9c3,0x2df17fac3df7c3df,0x1e82e4b2e81e4bef,0xff71dfbc3df8c3df,0x1e8852d]) (by decide +kernel)
def n40_d8_7 := decStates xRoots6 wBank 10 48 [0x731c7f3d47f2787f,0x163f8004597e340f,0x3c112fc00044bf2,0x25f86e0897e088fe,0x44bd01c112dc1e04,0x3b8ac3f9003f8600,0x7fac87f3dc7f158,0x7800a697e2c8fe24,0x3f0000c2f400030b,0xfe0781857810061,0x31fd4e1fcc81fcdc,0x5f9583f8363e83,0xbf0c8002fd580,0x60017e228005f810,0x28002fc5f000bf05,0x220005f81e0017e0,0xbf0dc002fc001fc,0x15e0f0005f80e00,0x2f430000bd0280,0x9a8fe1c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_7 : LevelN true n40_T 8 n40_d8_7 := n40_g8 (decHints n40_P 3364 [0x10b08fe191119111,0x1121110111510b2e,0xe10b131310b11181,0x4b9e11d3df2e14b8,0x3df9bbb4b4bbb2e1,0xbbb4bbb9b081df2d,0xb06fe1911191119,0xb1110111510b2e1,0x1ac111ac10b13131,0x1b71e22e12de12ae,0xe1911191111e21b7,0x10b1e1ab1110b08f,0x18111210b131310b,0x12d0df1113d3df11,0x4d3df2e14b2e158e,0x50505052e14b9e1,0xb1910b14bbb4bbb,0xb191910b08fe191,0x1181112111011151,0xf9e126f1115d3df1,0xb6e169f5e14b11d9,0xf06d3df02b022e14,0x1eb1a4b24b20181d,0x45faa0009ba0eb0a,0xdfbba28d2dfaa11a,0xaa000213df2aaa24,0xa55a0ad3df0a6aa6,0xde2dfbba79d3df7a,0xb6b0a6b0bbaa9b00,0x1e0907c2df590556,0xeb06b070bb2e0606,0xb515150b562f550,0x8b25585885521e5,0x70a050500060600,0x505055e650050a0a,0x7bb7bb055bd3df0,0xa1e05a0301010101,0x233011ae3f31e05,0x61163a000a000a0a,0xa73e3df7a250a2e0,0xf03a333a301e32b2,0xb1e10b0b6169e1ca,0x15158b2688862110,0x161e12b62b60103e,0x211631313dd3df2e,0xb0101151566161e1,0x1df10e3df2b71662,0xe11e3910091001cb,0x3031010101010101,0x203330b01e10b0,0x5e3005000500080,0x1616161210107e3,0x10b165e17272055e,0xdf646cb64b6110b1,0x16110103e1515313,0x564e3df1e1613131,0xb727b27167112011,0x47071716c3df72b2,0x478b2788872221e7,0x20708850805752b7,0x373ed3df7a2b7277,0x2050572b16167737,0x9c0cfe02277722b,0x300303fe0bd3df6e,0x2df64e3df61b62b6,0x2e02b1b2b1b3e0c9,0x1e310102e101005,0x301e301101010101,0x31012e052e0113df,0x5e0303161616121e,0x9000900072725e3,0x300b010100b08fe,0x30500080002032e,0x2b1b5e05e3dfee03,0xf5e09ba6e3dfa1ba,0x1002b1b2b1b0381d,0x11001e11e391009,0x306e310101010110,0x203330b01e10b0,0x8e3005000500080,0x110011507e3d12df,0x50002016161612,0x1010727200500050,0x1773df12121e11e3,0x115d12df2e3137f,0x616129e305050502,0x8f27e3df2161,0x10100b06fe090009,0x30302032e0300b0,0xae0c3f0008e3df00,0xb7cb7222cb229e02,0x3910091001e25e0c,0x10101010101e11e,0x3330b01e10b05e31,0x500050008b00020,0x618b12101000fe30,0x8b28b2055e020161,0x1110110191009100,0xf010101010148f10,0x1e10b2e0101d83d,0x800020319190300b,0xc8f0009e3df000,0x1011b01000101e1,0x12101019f0df0010,0x20481df5e01a1a1a,0xfe1911191112b22b,0xb10b1310b2e10b06,0x1116111811121310,0xe002fe11b1109e16,0x8a4e2121271b71b5,0x222b002a112a3f22,0xa2af03df6b2ee2df,0x2ce3df2a2b1b1b2e,0x121212122a1e2a4e,0x2328a1e28a2e2332,0x14df22332b002a11,0xaf03df6b22324dff,0xe282a22b00aa11a3,0xe32333a3a3a3a331,0xc2df228c211333a2,0xb2cb2a20c2df2a25,0x2db2973df2e22b22,0xa28a8c28204df8a2,0x32b8c2a34df2b2a2,0xb8c2344df8cdb233,0xfa2baacaaaaca8cd,0x28a8ee3dfbb26d2d,0xdfcb2cba2ba3338c,0x2b2cbacba8c2afe3,0xc23c22bdb2bdc22b,0x67712b12b02b01b3,0xac4df41b25261bfb,0xb1b005005551b242,0x13df6b1b4e94df41,0xa2bdc07703a3a770,0x821bdb1b2f3df1a1,0xb0bfe10db1b00028,0xdf8b20b1e10b2118,0xf8b218b18b8b2bc4,0x196f1118b8b21f4d,0xe1fe3df13131139e,0x3df7e196f5e196f2,0x3b3b1e11ba8f1b2f,0x3b23b1e2923b3b92,0x823b23b2e23b23b2,0x2b5a0ba1a1a0ba88,0x222321e83259b0a0,0xa4b2a24ba8b9b3a3,0x23f3dfa2828222a2,0x8824ba2baff2df2a,0xb2b9b28829ba4ba2,0xb3b903b3b82822bd,0x22e03b03b1e0903,0x1b0b688803b03b02,0x8b53030220b611b1,0xe4df0e1b30008832,0x60a066e03df0e1b4,0x3dfa082802500050,0x6288250052b0a06f,0x282050508024b64b,0xe121121912291228,0x1e21212121210102,0x2521e0220b21e10b,0x25e4df2223191923,0xb021114b1d03df22,0xf3df212221221012,0xa112112101a21217,0x1e202b02b02021a1,0x10b0afe191119111,0xb131110111510b2e,0xf1119f3df1310b10,0x2df111dd3df8e1f6,0x3df11181118111e1,0x882be1af0df111af,0x22b681df2bbf3df2,0x181813b13b5e1828,0xdf18d3df2e13b13b,0xdf18f3df18181602,0x1ab1ab1ab1ab1ad0,0xdfcf3df1e81ab1ab,0x1e8952dfacfdf3,0x100b08fe0900090,0x80003032e0300b01,0x72f000ef3df030,0xe0004df008be04b0,0xe04ba4ba2b288825,0xe10d1a1a9e182825,0xaafba894dfa0b1a1,0x3132e1cbcbaa4b4b,0x1a1a1a111a111aa1,0x2202023a131a1210,0x2226bb4b62bb1212,0x22253f2a8c4df2bb,0x32001e282bb25005,0x22bb23542df2232,0x2b22bcb1a120bb2,0xb22524df024df220,0xeb06b0220f62df6,0xbfb6441eb16b9beb,0xb530300034355a66,0x6b1b556b05a4df06,0x3f2df1b6b70a4df7,0xdc44345f4a343a00,0x250f6b1a1a04409b,0x17e06b6b00026b3c,0x982df894df0c0410,0xd2df1e0ad3df0a0c,0xc4df2b714df1b508,0x22df3e01b1b2b2be,0x2b300f0030305,0xb0206b00101a0a04,0x10b147e1350f0302,0xd2df3e161a1e00b1,0xb1b2b74b72d1b61f,0x141112b313101111,0xf16b12b12101e101,0xbb2bb1214e215b1d,0x222b1b1bbbcbbb4b,0x282bb232382a3232,0xe23a3f223232bb4e,0x22202b021a122bb1,0xcbb27b2bb226b26b,0xb13c1bbbb3cebbb3,0xa7bb2b77bb4b7bbb,0xf2df2bb88ace3df2,0xdfbbabbb34df2e24,0xa1e2dfbbbbabbee3,0xdf23bb3a3204dfbb,0x1a1abba3ca2bbe34,0xaa03c0bbbb3c3cbb,0xbe1323c36bbb3cbb,0x60b1e10b0bbb1f5f,0x8b2cb8883c261b1b,0x16f2df3e19f3df1a,0xcb1122df2e17f2df,0x313af3df1e1fe3df,0x1e12110d1f5f1131,0x4df1114dfcb3c10d,0xb3c1af42df101121,0x1014e01db1df16bc,0x883c21e064b4b604,0x3e0ef3df0a8b22b8,0x2b1e09f2df08f2df,0x40030303004df000,0x2b1e020101a2b3c0,0xc1c911ca01bf06b0,0x10101e11e31c3911,0xa342f311c11c1212,0x2df1e05a0ba1e10b,0x8a88b24dfbb2258d,0x3e3f8e38b2ee2df2,0x2101a3342f5e38c3,0xf06b02b021a1a1a1,0xb147e16b23c2050,0xe4b2dcb64460b11,0x70df1a03df110ecb,0xb1313114111cb413,0xdfa52df424df1e16,0x8e01acb112011314,0xdf06b66c6c604101,0xf2bc24df1b2e0bd3,0xdf001b1b2b2bfe4d,0x22df1e0c03df0b03,0xf003030040002b6,0x2df424df0660df30,0x5a2df01010d0ad9,0xf2b0022b2b1e06b,0xebeb3c3c27b27b05,0xc3c13c17c3df3c3c,0x3c2744774b4b7441,0x442e28b2fe2df888,0x4422e2df3c9b9b3c,0xc33c3a3204df3ca2,0x414df2b2b1a1a2d3,0xfa220e6b26b203c0,0xa2c2dfeb3beb543d,0xb2df9b9bf43dfa3b,0xfeb563dfa2debaa4,0x6bbb3cebbbebaf1d,0xa3cfdf0dfa6bebeb,0xd3dfaaca4ba4baac,0x2dfaec4df714df9,0x2dfbbcd2df9d2df8,0xa5d5d6b8b4f2dfee,0xb422dfac34df9b2e,0xe2dfbbabb304dfa9,0xdf0dfa444df5d9b1,0xbba3ca2da2da5d6b,0x6bbb3c3cbb6ba2da,0x3cbb6ba81dfc24df,0x2e11c2df19b6bbb,0x12121e3d63df3101,0x9be70df119b1419b,0x3dd2df35ad2df005,0xdf29bc34dfb34df2,0xe3101e70df3331f2,0x3e3f31419b1cb121,0xf5e38c3040402b02,0x1eb16b9b24234b1d,0x31416b121210102e,0x6b2e31c3df30c3df,0xbd2df006b380df11,0xdf26b444dfe34df2,0x3df3803df1e32f2,0x6b1cb12101380df9,0x3040402b021e3141,0x38c36b242362df2e,0xe292229222342f2e,0x2520b212120b08f,0x2328b2223233e202,0x27fae21b5e232822,0xa222cb222b1b1ba2,0x1b2b1b2b1e2cbacb,0x1e2]) (by decide +kernel)
def n40_d8_8 := decStates xRoots6 wBank 10 48 [0x70d87f0087d0087f,0x7a0c8fe510fe350f,0x1fc531fd571fc191,0x43b8443f9083fd66,0x7c07340bb3e47f08,0x3f9143fd6a3fd683,0x7f0d07f2487f218,0x78103e17e4f8ff5b,0xd1fcbe1fc440c8a,0x383fd6e3f9f43f9,0x2feb8020bf07077,0x105f8be0417e1801,0x20bf03c082fc6d0,0x6040fe220105fd72,0x7c37020bf0e0082f,0x4f83c0417e038105,0x7f01c082dc07020,0x5c8fe520ff5d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_8 : LevelN true n40_T 8 n40_d8_8 := n40_g8 (decHints n40_P 3663 [0x2df6b2df90943dfa,0xdf04c0053df0908b,0x2e0a72df064c05b2,0xfbf0a73df02b0bb,0x550b61a1a0b6555,0xa2bb8a8bb2a55303,0x63000dd4df354df3,0x60c82dfa854df06,0xdfa5014f0954df05,0xdf028fae54df00f3,0xa364df0104dfa3e2,0xdf65005003df067f,0x2df6454df6bb6154,0x54dfbb05050505e9,0xf4c843df2d1dfbb5,0x56b72df4c64c7b2d,0xf4c273df5cf1df4c,0xdf4cb73df4c8c1d,0x6a82df754df64c8c,0xfde3df514f954df5,0xdf7e2dfbc1dfd54d,0x3dfe1f264df104,0xa92df6f54df65665,0x4df5f92df6464df6,0xf5564df5942df506,0xdf664dfa54dfb52d,0xc1c911ca3d1df8b1,0x102e11c111c1911,0x11c1e83df1c12121,0xba1e10ba5c31fa1c,0xbb225dc2df1e05a0,0xe1319191c3a228a8,0x21922df0b64df101,0xf1a4e2df1211f3df,0xa12101a179fac64d,0x1df0eb02b021a1a1,0x1119111eb23c20c8,0x1510b2e10b08fe19,0x1311181112111011,0x1a22df7e1310b10b,0x4bbbae189f5e14b1,0xdf074dff64dfbb4b,0x4bbb4bbbc52dfd81,0xb08fe090009000,0x2032e0300b0101,0xb8e0305000300080,0xba2b1b2e0c4f5e01,0x5e00a2dfa374dfa1,0x3b923b3b2b1b2b1b,0x3b23b23b23b2923b,0x3b2e23b23b23b23b,0xba1a1a0ba88823b2,0x3e83257c0a02b5a0,0xba32228b7c3a35d2,0xed3dfa4b24ba4b24,0x2df2b22dfa774df2,0x2df85d28288282ac,0xfa974df2204dfa5e,0x824ba2ba103df2d4,0xf28824ba4ba4b288,0x2822be81df2b474d,0x1e4b1e3b1e89e3b8,0xf902df674dfcd3df,0x4df5e2df2e8cc2d,0xe4b103df8c874df2,0x574df1e82e4b2e81,0xe31e859fd7fa74df,0xa2dfeb91553df6b1,0x6b121210101e191d,0x1e10b6b08fe31eb1,0xb225db1e056b0bdb,0x8b28b20e8bc74df8,0x18b12101a80df333,0xb006b08b021db16b,0x8b22c74df8b2200d,0xeb91a53df6b1e38b,0x1210101e191ba2df,0x11cfeb1c73df6b12,0xe10b68e3532dfde3,0x4df22551e0550b61,0x210153332286b8f7,0x550502116116161,0xb2184df084df2055,0x10091001e34d1df6,0x1010101001001e19,0xfe39333933310,0x203330b01e10b,0x2101000500050008,0x7272055e01616161,0x1911c1c911c1c3e3,0xc11c1c121210101e,0xfe39333933311c1,0xb0ba90df1e10b6b0,0x83c225ca2df1e056,0x101a90df3332286b,0x21a90df16b1cb12,0x23c20091df06b02b,0xf54b59591551e16b,0x4b511551e191382d,0x15514b14b1714b11,0x11551e131292df53,0x4df1714b11c22df5,0x1e10bab1401df170,0x5258585251110bab,0xb11abab0b555050b,0xab16abab1ab11aba,0x554b5554b5551ab1,0x4be52df555884df5,0x2df4b4b151e174b7,0x4b14b14b14b2e128,0x4b14b2e1192df151,0x1ab1501df1804df1,0x5884df54b54b5ab1,0x1ab14babab1ab86f,0xb591551e11e4b1ab,0x7b121215151e1911,0x1e1311b5315517b1,0xab12b12b12121515,0xb0b21110bab1e10b,0x550b0b8b28b8b058,0x11ab11ab1b5551b5,0x1ab1ab18babab1ab,0x51b5528b28b58b22,0x9c27fe08b28b255,0xc6461b1b69c1b61e,0xe84df3e0ab09c09,0x1b2e01b01b441b4e,0x14b7b914b75e1060,0x17b17b121211b179,0x31882df9b31ac72e,0xb19b16b121211b17,0xab1ab110bab110ba,0xb11ab18babab1ab1,0x8b0b25707075711a,0x1110b0b8b20e8b4b,0x8b221b71b728b8b2,0x14b0c5e18b8b224b,0xb14b10c15914beb9,0xd3df0c2e1eb16b14,0xc1531782df9b313,0xbab19b16b14b14b1,0xb1ab1ab110bab110,0x1ab11ab14babab1a,0x20c0b500c00c0b51,0x50c511124b80c84b,0x4b4b6b0c550c550c,0x10914b591555e16b,0x114b14b1712b1101,0x310b5310b5011ab1,0xf1712b1d22df0150,0x10bab1601df1904d,0xb11ab11ab310bab3,0x1e1ab1ab16abab1a,0x6e4df55525858525,0x54b05055392df555,0x172b72b055194df0,0x4b914beb914b6b5e,0x1eb16b14b14b14b1,0x1f310b9b310b6b2e,0xdf6b14b14b101f10,0x310bab1dbf9b1d04,0xb1ab1ab1ab310bab,0x6b11ab11ab14baba,0xb26b501f06b001f5,0xb1e4b11124b86b84,0xb4b6b6b191df01f6,0x910b5011ab3e16b4,0x4b05150910b50b55,0x52e14b14b1712b15,0x1011031372df5315,0x1ebf1e04df1712b1,0x11ab910bab910bab,0x1ab16abab1ab11ab,0x555258585251e1ab,0x55582df5557e4df,0x2b055394df054b05,0x14b111153df172b7,0x4b910beb910b6b1e,0xb14b14b1b6f4b4b1,0x3df6b2e14beb14b6,0x3df31272df9b315d,0xb14b14b1e22df1fd,0x10bab910bab19b16,0x4babab1ab1ab1ab9,0x94df56b11ab11ab1,0x4b26b5472df06b04,0x6b1e4b11124b86b8,0x4b6b6b291df594df,0x91001e11e36b4b,0xe310101010101091,0x10babbe30b3330b4,0xb11ab11ab110bab1,0x203331ab1ab1ab1a,0x2000500050008000,0xa1e11e37272055e0,0x121010914beb914b,0x3330b4e31eb16b12,0x10bab110babbe30b,0xab1abab1ab10dab1,0xdf1e05a11ab11ab1,0xf28a884b4b225072,0xb02b023338b2172d,0x12e06b24b2093f06,0xb10b063032e06010,0x42df603035500010,0x406b0701b1e03037,0xbfe061e0262b2060,0x1e65e08b28b68b21,0x8b2e62df08b008b0,0x90e3b98e3b8e08b2,0x551e61e3b1e83e3b,0x2df1e535442df535,0xbdb2bf04df1e85f2,0x561e5150b5150b52,0x2502e821e81e61e8,0x2df2e53e88b55505,0x902202021e01e8f5,0x2020202021e09022,0x2002030223022020,0xb2120b2020202020,0x21e61e2560055120,0x4df2220030322282,0x22202d62df2228e,0x2202021e01e20505,0x202020020902290,0x3022302202020202,0x120b2020202021e0,0xe61e2560055120b2,0xf222009092228221,0x2202c62df2229e4d,0x1e11e31e2050502,0x101010109100910,0xb0110b008fe3101,0x1616181210015011,0x5000800020333,0xe18282052e083e05,0xb3b913b3b913b3b5,0x13b1818113b3b113,0x53188f531552e13b,0xf181811032df5115,0x10bab1901df1114d,0xbab11abab110bab1,0x1ab16ab1ab1ab11a,0xb80b0b8828111ab,0xdf555ae4df555058,0xdf55565f855e8b62,0xe11e8062df555c94,0x3b13b181813b13b5,0xf18181142df152e1,0xab1ab1a01df1214d,0xb1e60dfab1ab1ab1,0xb94df565f2e8ab1a,0x2e010101e8a62df5,0x61615041e0303055,0xe0254262f0505600,0x101004040701b055,0x5043e030303552e0,0x42df05056006161,0x40701b053e02542,0xbb02b01b22b26b04,0xdc4b6b02b01b2bb2,0x42251b6b1b6fb66b,0x2248884202088588,0x1b57a4df1b051b1b,0x4777441b6b1b1b05,0xe0703032e0101074,0x8887207700617171,0xdf07330330505227,0x6b2b707075e0e42,0x1f7a1f17b16fb604,0xf1d32df16fb6070a,0xcf3df7bf3df72f3d,0xb10b60b5f2df7070,0x266fb67672e61610,0x151165658b268886,0x565661b6352df761,0x66a4df6052df7050,0x3b57476b9b1df71e,0x45070830dfeb73b4,0x665070ff3df9b754,0x5452757883e53e65,0x474741e54505055,0x82056006665665ee,0x3e05000d42df0528,0x5506062e04040505,0xb0701b1e090cc590,0x62f5305506060406,0x50406b0701b1e030,0x5e65005150b5150b,0x50500025858521e5,0x471b00558a4df000,0x1e02c3df1e010107,0x1419b1e0403030cc,0x40022b4204fb006,0x1b2b42e0400462df,0x6040a1f141604700,0xb10b040f64df141,0x6464646664646661,0x471b0505664611f4,0x500556650efe0667,0x57a2df0600602e6,0x505762df05004545,0x1b7471b2e05500,0x7830dfeb72427057,0x72427cc70708c3df,0x574df7474df2b49b,0x76763e7703df7070,0x77471b7747288277,0x1afe0741e7470505,0xe5054e01e61e01e5,0xdf06ce0662df0501,0xfcf40463df50c72,0xf062e0406b02b01b,0x2df40bd3df50d82d,0x2e0406b02b01b0f3,0xb66a4df659c669c5,0xdf00e84df66b6461,0x400045458a2df6a2,0xb862df962df562df,0xe25551b001b6b441,0x25921b5925526261,0x25526262422b2e25,0x422b2e2525321b53,0xb21e5150b5150b52,0xb8b08b2e21e628b8,0xb8b2205858555228,0x8b28b25551b55228,0xf1df5905506061e0,0x409b0702b1e090e,0x503062f530550606,0x9b0702b0132df00,0x5005150b5150b504,0x55525858521e55e6,0x9a4df05050500303,0x506061e07472b055,0xb0cc005090cc5905,0x550606040eb0702,0x702b1e030832df53,0x150b5150b5040eb0,0x5858521e55e65005,0xf050505009095552,0x7472b055aa4d]) (by decide +kernel)
def n40_d8_9 := decStates xRoots6 wBank 10 48 [0x73847f3807faec7f,0x7e588fe448fe438f,0x1febc1fc7e1fcfb1,0x23f95e3f95c3fab2,0x687f2087f1ac7f32,0x360fe218fe118fe4,0x44f1fc7b1fc701fc,0x70605f88a3fd7a3f,0x7f0785f2bebe1fc1,0xff608ff600ff5f8,0x701c0f2fc571fca0,0x7f618fead0ff610f,0x1fc411fec51fec41,0x3f9803f8bc3f824,0x4c7f5487f5447f2f,0xaa0fe3c8fea]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_9 : LevelN true n40_T 8 n40_d8_9 := n40_g8 (decHints n40_P 3890 [0x10910091001e11e3,0x8fe31010101010,0x6121010110b0110b,0x80002033316161,0x17272057e0500050,0xb1515914b591555e,0x531552e1414b1714,0x1714b151531732df,0xab110bab141314df,0xb1ab11ab11ab110b,0x25111ab1ab16ab1a,0x50b50b555258585,0xb555ba4df554b2e5,0x3b90e3b98e3b7474,0x35551e61e3b1e81e,0xdf1e81e535632df5,0x50b5150b52b44414,0x21e81e61e8561e51,0x3e805258b55502e8,0xee01e8555ca4df55,0xce0f83df2e090009,0xb0100bae030003,0x9f8e0eb440c1e1b1,0x909050008000200e,0x90009ce01b441b00,0x4df2e03000303fe0,0x1b100b0100b6e063,0xf7f8e09b440c1e,0xb003030500080002,0xfe090009ce01b441,0xb0100bae03000301,0x8b28bea4df8b2100,0x1df5e021e0cb440c,0x50008b000200b9,0x9ee08b28b20080,0xb6e03000301fe090,0x822100b0100b2e04,0x23e024e04b747222,0xf0001b4df0009090,0x9ce01e200ba1d,0x4b6e03000303fe09,0x2822100b0100b2e0,0x23e024e04b74722,0xdf0002b4df000303,0xcb071e01e200ca1,0x3e1df490763df72e,0xcb070406b020290,0x502df4308e3df72e,0x7004006b020230,0x8b8b2170b7170b77,0x2005700576b7472,0x21e8b2200700708b,0x9ee08b228b220002,0xe03000303fe09000,0xb0100b00b2e04b6,0x4e04b7471e8ab010,0x800022e01a4df008,0xe11e80050008b000,0x10b0910b01001005,0x101102e101010109,0x101010310031001,0xb910bab11ab11ab1,0xab1ab1ab1ab910ba,0xc91df5e01b01e1,0x4b4df00080002,0x5e11b441b00da1df,0x1091009100110110,0xb01001002e101010,0x10101010310b0310,0xab310bab11ab11ab,0x1ab1ab1ab1ab310b,0x200d91df5e01b01e,0xf0006b4df0008000,0x5e11b441b00ea1d,0x101091009100101,0x100310010102e101,0x1ab11ab101010103,0x1ab110bab110bab1,0x5e0201e1ab1ab1ab,0xb08b0000b009bf,0x200fa1df0008b4df,0x110011005e18b28b,0x1010101091009100,0x3100110011002e,0xc0abab1010101031,0xbabab11abab119,0x1ab10eab110bab11,0x1b0001b01e1ab1ab,0xf91df0002a4df000,0xb00080002000,0x1e11e31b441b0b05,0x1091009100100100,0xe393339ae3101010,0xb010101e3734df2,0x410c11b12110b011,0x2000a1df5e03331,0xdf0009b4df000800,0x1e11e31b242000b1,0x1010910091001010,0xe3834df05fe31010,0x2110b0110b010101,0xe0203331410c18b1,0x8b0002001a1df5,0x1b1df000cb4df0,0x2df076f1e08b28b2,0xf490863df6b2e0d7,0xdf6b02b01b901e1d,0x2df076f018f40f73,0x3062f43056b2e0e8,0xf40614df6b02b01b,0xb592df0076f0b01d,0x4df1b16b0b4140b6,0x546b446b1b76feb,0x302a1df5432f4df3,0xf43f4df00401b01b,0x2486b8421b002a1d,0xcf6b40c4df41b000,0x110011001e11e3e,0x3101010109100910,0xb01100116bf00afe,0x12ab0110b0110b00,0x203331410c11b,0x1df0003a4df0001b,0x4df000800020003a,0x1e01b242005000fb,0xcc49056b2e0cc0cc,0xcc40cc6b02b01b90,0x3df6b2e0a1f085f0,0x2b01b3078f4309e,0xb6ba1f0085f0406b,0x5fa1f1b16b0b4140,0x9cc90546b446b1b8,0x401b01b90faf54,0x8421b00faf45f4df,0xe16b441b0002486b,0x93df2e19131913e,0x4df2e13191319ce1,0x8e10b1110b8e193,0x4df1112111215e01,0x1e2112b1df1114c,0x303fe090009ee,0x100b2e0490df6e03,0x6c440c1e1b100b0,0x800022e04a4df5e,0x1b441b905000900,0x303fe090009ce,0x100b6e0a34df2e03,0x28bbc4df8b2100b0,0x36e021e0cb440c8b,0x9c4df0308b000,0x1e38b28b2003b1df,0x91b63df6b10101e1,0x416b121291cd1df4,0x6b101290df08fe31,0x6b1cb12110b4110b,0x1b0200540054141,0x32286b8422004004,0x90009ee06b24233,0x70df6e03000303fe,0xe1b100b0100b2e01,0x4df5e01a2df440c1,0x3000800022e05a,0xdf44e21b441b3050,0x2243e272121219c3,0x4b22732323774df4,0x1e205052416162cb,0x82323fc4df422424,0x5e1224242223238,0x711b914b69166101,0x316610102e1416b1,0x16b1711b31bd1df6,0x10babab1ab16ab14,0x1ab1ab1ab110bab1,0x60b0560b05611ab1,0x6868626006006060,0xb23b1e27471b1112,0x8b223b2223b23b23,0xb24b82828823b23b,0xb8b225d222422b24,0x4b444b8282882426,0x6b446b8b28b4b8b2,0xb1e81e428b8b21e8,0x22ad1df88b8b88b8,0xe3b90e3b1e89e3b2,0xb1b562b2b61e3b90,0x1b2b1b30e1b1e851,0x1e856656b2b2b6b3,0x64b611b0b611b0b6,0x1b8b501b251e86b,0x82888281b551b55,0xfe29222901fe26e8,0xe21e2b3e23222303,0x4b4b6b120b2120b2,0x2b2b6b025204e26b,0xe285e2322232226b,0x22303fe29222905f,0x120b2e21e2b1e232,0x4e26b4b4b6b120b2,0x2226b2b2b6b02520,0x1e11e385e292229,0xb3b913b3b1212101,0xfe386e313b13b913,0x10bbb18121014b00,0x80214b16b110b4b1,0x6b0054c1df005bb0,0xb1df221e8220e7f0,0x388ab1df2888288a,0xb181813b13b5e133,0x13b3b913b3b913b3,0x2df10e3df2e13b3b,0x319f3df6b1818123,0xb19b16b312c1df9b,0xb1abab1ab1240dfa,0xab110bab110bab1a,0xd4df56b1e811ab11,0x4df6b06b53c1df04,0x80b80b8286bbcf5d,0x18840f2e80b840f2,0xb02b2b1b1b0e2b11,0x1b1b0e2b11b17b02,0xb02b0df3df6c2b2b,0x1b9c1b9c11b12b02,0xb6c9c0e1b61b61b,0x51b1b11b10b10b1b,0xdf601b050c94df6c,0x821b9d660e1b66a4,0x445d4df88b1b281b,0x1b1018d4df1b6c6c,0x3b03b1e06611b100,0xb3b903b3b08082e0,0xe04b04b03b03b903,0xf430ef3df6b08082,0xb004b0406b301c1d,0x16b0b4140b6b1e84,0x54005408086b446b,0xe828882800400400,0x3fe09000906fe05,0x1e0440df2e030003,0x100b0100b028b8b2,0x7a4df5e020cb440c,0x8b28b28b2e022e0,0x222909fe20050008,0xb442b3222301fe29,0xb24b444b2228222,0x2521e41e2120b212,0x282922296e202220,0x2305fe29222906fe,0xb2228222b442b322,0x2120b2120b24b444,0x6e2022202521e41e,0xb1e89e3b28232223,0x562b2b690e3b94e3,0x2b1b2b442b1e8544,0x61e8566531b1b434,0xb6140b1b0b64b64,0x4554551e8ab1b11b,0x80824e80425048b5,0x2e02c091f1e02e82,0x193df2c2c02b01b,0x3df1b3df0e2c02c4,0xfc091f2c9054900b,0x40814df02b01b2e0,0xb44df844df944df0,0x3df30c8f430a44df,0x1ffc1bfc0091f350,0x40b91ffc4491f1b9,0x401b01b1fc0b41,0xb441b90549054004,0xcd4e08db248421bd,0xf02b01b2e0e72df0,0xf0d6f40683df283d,0xdf793df493df593d,0x733df9032f490693,0xb01b2e0f82df0cd9,0x34df124df914df02,0xdf303df0c01df40f,0x4df264df254df354,0xcd303df30543016,0xbcd9d4df1b692df0,0x140bcd2a2df44cd1,0x401b01b14a2df0b4,0x41b3054305400400,0x8421bc6fdb4be4df,0x22e0cb074e08db24,0x993df040383df020,0xa93dfb93df893df,0xb079833df90f2f79,0x400a14df02022e0c,0x44dfc44dfd44df00,0xdf30c3f730e44dff,0x60df00d60df73603,0x78b28b0f4df8b27d,0x2170b7170b7cb74,0x57005700700708b,0x28b8b228b228b220,0x1414b5e10008b8b2,0xb14b414b4b14b14b,0x3df1e1910b4910b4,0xb14df14b14b1411e,0x431764df864df141,0xab1ab1ab1ab3126f,0xb910bab11ab11ab1,0x453e44b44b910ba,0x48424b4b444b0454,0xb14b1414b8e184b2,0x4b4914b4b1414b14,0x4b14b14101f1e191,0x47f41224dfc14df1,0x1ab310b4310bf0f1,0x1ab11ab1ab1ab1ab,0x44b310bab310bab1,0x444b04540453e44b,0x58e184b248424b4b,0x4b1414b14b14b141,0x14151e1914b4914b,0x1f141d14df14b14b,0x312d0df431964df0,0x1ab1ab1abab1abab,0xbabab11ab119cab,0x45abab110bab119c,0xb5040b545545545,0xb248424b4b444b04,0x17b121214178e184,0x1e1914b7914b7b14,0x141e14df12121417,0xab31ac731a64dfac,0xab11ab1ab1ab1ab1,0xb2110bab110bab11,0x7570757474728b8,0x28b8b0b28b228b22,0x1e11e31118b8b0b,0x15c415c5c1212101,0xdfae3915c4915c5c,0x33393044df5e3044,0x1cb12101b90df939,0x110b4110b9b1419b,0x540054040402b02,0x389b2284229b2420,0xf9b121210101e14e,0xb3df9b1cbf41783d,0x150afe39141f4917,0x10b6116116161210,0x550550502110b61,0x2ce4df4200550055,0x89b2284227d1df9b,0x9b121210101e14e3,0x60f4918b3df9b141,0x4df5e3144dfae391,0xb12101b80df5e314,0xb4110b9b1419b18,0x5400400408b0211,0xb228b228b2200540,0x3338b8b228b8]) (by decide +kernel)
def n40_d8_10 := decStates xRoots6 wBank 10 19 [0x75187fb187f3787f,0x6e5f83c1c17e170f,0x2fc071fc7a1fc070,0x6050de048de0f00e,0x6c771ec431dc6b1d,0x3d8f03d8783d89a3,0x807d284]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l8_10 : LevelN true n40_T 8 n40_d8_10 := n40_g8 (decHints n40_P 1131 [0x3133e1293df00fe1,0xe1244dfce1913191,0x10bbe13191319193,0x202e1015e0110b11,0x7fe015c122e1211e,0x3000301fe0900090,0xb06c6462b62b61e0,0x900098e0100b0100,0x5082e0202b442b00,0x303fe09000906fe0,0x6462b62b61e03000,0x100b0100b03a2df,0x2b442b00300038e,0xb70df1e205082e02,0x483df2e2422b2cb2,0x3dfcb3dfdb3df242,0xf9280f492eb3dffb,0x2422b2cb2cb9933d,0x4dff14df8b225d22,0x3df206f42344df32,0x284328874df87c40,0x2cb44c70df403df3,0x70df8b28b1f4df8b,0xb4140bc70dfcb44c,0xe94df428b8b21cb0,0x22045404544dcf44,0x8b328b8b328b228b,0x23b1e23c3df4e28b,0x2422212121ac3df4,0x2cb32323974df42e,0x422744141cb4b227,0x81e28b2242220404,0x8823238b8b1e2442,0x1416c0406c46c323,0x74df4424df44e3df,0x649c141374df0400,0x410b10b40b49c464,0x4050ba4df4546461,0x64b44cbdb441b440,0x10b00b1010b40b1e,0x2e24252cb261e215,0x3df5c3df242583df,0x52cb2692c0f4924c,0x2524df024df2e242,0x2174df274df257f4,0xf66f60df53254f43,0xcb64628b8b25f60d,0x8b8b21cb0b6140b6,0x2048504854554552,0xb028b8b228b228b2,0x9000907fe02228b8,0x1e09c03000303fe0,0xb00b09c6461b61b6,0xdf3e0ab0100b0100,0xe0201b441b4e08a4,0x427b1b2b42b05082,0x2b04040bc3df42b2,0x42b2422b42b1b2b4,0x9d44bf04040a74df,0x6464b44b74ac471b,0xca4df454447476c,0x8288b424441b0405,0x808b8b4447741b84,0x3b253df3b0208850,0x3df1e4b1e3b3e89e,0xc2df332df0d4df2e,0xcfde4df924df1e8b,0xe4b1e81e4b203df2,0xcfee4dff94df1e81,0x1e89e3b1e8162dfc,0xf5d3e3df1e4b1e3b,0x5db24df3e85d432d,0x1e4b1e81e4b5d3cf,0x1dffe4df0a4df1e8,0x105e11e8262df89,0x2e14b14b12b11b1,0xf1e24df12b11b101,0xbab1ab19cab1211d,0x1b01b1ab1ab1ab1a,0x1b4b1b0f91df09c0,0x121210101e11e34b,0xfde31fc0df1a83df,0x2892df101984df6b,0x1b0216bf16bf1cb1,0xdf203a1df02f4df0,0xb12b5e18d1df24f4,0x2b2e14b14b121211,0xdf1f24df121211b1,0xab1abab1abab1511,0x28b8b21ab1ab1ab1,0x28b21b0bf1b7f4df,0xb12b11b10105e18b,0x2b11b10102e14b14,0xab1ab14cf1034df1,0x1b1ab1ab1ab1ab1,0xb1b035f08f4df01b,0xb11b10105e14b1b4,0x1b10102e14b14b12,0x1711df1234df12b1,0xb1ab1ab1ab1ab1ab,0x5f0bf4df01b01b1a,0x105e14b1b4b1b02,0x102e14b14b12121,0x811df1334df12121,0xab1ab1abab1abab1,0xf4df08b021ab1ab1,0xe38b28b208a1df0e,0xb14b121210101e11,0x1ab1ab00fe3ab314,0x8b021ab1ab1ab1ab,0x8b209a1df0005df0,0x101e11e38b8b24b,0x31bbf1b83df12121,0x16161612101500fe,0xf2205df205050502,0x9d1d]) (by decide +kernel)
def n40_d8 : List (List Nat) := (((n40_d8_0 ++ n40_d8_1) ++ (n40_d8_2 ++ (n40_d8_3 ++ n40_d8_4))) ++ ((n40_d8_5 ++ (n40_d8_6 ++ n40_d8_7)) ++ (n40_d8_8 ++ (n40_d8_9 ++ n40_d8_10))))
theorem n40_l8 : LevelN true n40_T 8 n40_d8 := (LevelN_append (LevelN_append (LevelN_append n40_l8_0 n40_l8_1) (LevelN_append n40_l8_2 (LevelN_append n40_l8_3 n40_l8_4))) (LevelN_append (LevelN_append n40_l8_5 (LevelN_append n40_l8_6 n40_l8_7)) (LevelN_append n40_l8_8 (LevelN_append n40_l8_9 n40_l8_10))))
def n40_x8 := toC16 n40_d8
set_option maxHeartbeats 0 in
theorem n40_len8 : 499 = n40_d8.length := by decide +kernel
def n40_d9_0 := decStates xRoots6 wBank 10 41 [0x70047f0187f0347f,0x7e0b0fe238fe168f,0x1fc0b1fc251fc5b1,0x63f8203f8543f80a,0x187f1407f0847f04,0x2e8fe1f0fe138fe3,0x40e1fc1a1fc3f1fc,0x78063f8763f8623f,0x7f0007f0307f0447,0xfe040fe190fe3e0,0x51fc5f1fc171fc30,0x703f8883f81e3f8d,0x787f01c7f0dc7f0,0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l9_0 : LevelN true n40_T 9 n40_d9_0 := levelStep_fast (nl := 499) (nx := n40_x8) (decHints n40_P 3714 [0xf322ff1fe1f951f9,0xb0bede12df12f300,0xf80f0bedab4bab4,0x3fb1f7df42df43f7,0x3b83b8b10fb42df3,0xe951f02fe98ba0f8,0xf61fc1fed4b4bed2,0xf41f3b3bf2f60f31,0xd4bedb0fe0f63f32,0xd4bed4b3b3b4b4be,0x64f02f3b3b13f4be,0xf3b23f03fd1fb4f,0xf95c95cf1fd0f3b3,0xfd5f72f7e1df9d0d,0xab21fabb8f0b1d38,0xf2e0df73f84f0b1d,0xf1e0dfc0fe2f052d,0x86d86e0df8b07f65,0xc335d0df3338be6f,0xd0df5cfc0df5c1d5,0xfbf5cc3f5c1cf5c6,0xf31d5ce0f5cc8f5c,0xf6f318f3ad0df3ab,0x1e3d5f72f38c0df3,0xf1dbbf1de5f1d8af,0x49f1d2d0df1d7e0d,0x9c0dfd3f82f26f1d,0xfcbf0cf94fc5fd6f,0x5ac0df37fce0df92,0xdf9599d11df2c70f,0x1df5e1df601df501,0xc11dfc01df73f56e,0x1dfa01df35e82df3,0xab60b5d12dfd9fb0,0x8b588f06f50b6ab5,0x16f8b3cf858211df,0x27f2c89f382dfc2f,0xcc4f56af0df2c62c,0xa4f2cd4f539ff8f2,0xf62cd1f2c401df2c,0xdf57fdbf56f5f47,0x311dfebf55f0df4f,0x711df901df67fd8f,0x586f6686f579f0cf,0xf6811df642f699f6,0xf517f5511df5df0d,0x7f0df69fc2f16f06,0xee0dfb9f2cf9f0df,0xb2a6f292928b2b2f,0x8b0b2b12df232328,0x8b8bab2982dfab8b,0xb2152df8b8b20b0b,0xe281e8b2942df8b8,0xf2221b22b24b24b1,0xcb230f2a9f8b2244,0x25cf2221b22b24b2,0x7bf237f2221df8b2,0xb28b77f8b24b1b1b,0x8b8b24b7bf4b7bf8,0x8b21bee0df1bc9f2,0x2328298b9021df2e,0xab8ab20b8702df23,0xdf288252df2880b2,0x88f62df288999732,0x98bae9f9f9962df2,0x2e22b22b24b24b6e,0x4b2b2b4b2fbf2e4f,0x1af28822e4b28882,0x2928282822ba4f2b,0x8ab20b88b8b23b29,0x288352df2880b2ab,0x72df288333632df,0xb23b2332862df288,0x23b23b2e23b23b23,0x38b232b32b34b34b,0x38c0df3e21df8b1e,0xe4b288824b2b2b4b,0xbd8f2bf21df28822,0x8883b89891e82822,0x8ab80b8602df8383,0x72df3e80e8b0b8ab,0x88b9e3b762df8881,0x1b564b2b61e3b8b8,0x2b231df8b888b51b,0xb888b56652b9c0df,0xf8b888b8b4b64b68,0x88b88b1b51b58ba2,0xf83838883b89891e,0xb8ab8ab80b8502d,0x532df888552df888,0xb888b9e3b0e8b888,0x31df97f1e4b1e3b8,0xf8b888b90f431dfb,0x7fac0dfc31df931d,0xb1e4b8b888b1e4b8,0xfd31dfa31df8b888,0xf8b8b888b8b83fb2,0xe31df0946f9021d,0xdf4b0b0ef1df0303,0xd2fab0a82dfaba41,0xb8b09990b0b541df,0x41df36f08b1b8083,0x2df66fb1f0272df8,0x946f99141df5e9e5,0x4b0d2f1e9341df7e,0xf0441df03b01b2e0,0x3b3b1b4b00d2f01c,0xb01b4bd2f4bd2f1b,0x9ff8f941df00af03,0xe31df03b1b3b1b03,0x751df02d1df09090,0x461dfb7f0b04f1df,0x51dfbdab0b82dfab,0x8081b8b03330b0ba,0x372df8bf52f08b1b,0x30c52dfd51dfc0f0,0x1b2e0051df0bd03,0x3bd031f0651df02b,0xf1e3751df03151df,0xf851df32b31b451d,0xbd551df318f36a,0x1bbde51df1b251df,0x1b351dfbd161dfbd,0xdf361df07af01b0,0xb261df1b05f0df4f,0x8f090908b0431df1,0xb0cf1df030308b00,0xbab0c82dfab8b8b0,0x8b8b288b00b0b8b8,0xf8b8b0472df8b8b0,0x22e04b04b1e0452d,0x4b0cb002f075f020,0xf0d6f08cf02022e0,0xf8b24b34f0034f34,0xb34f4b34f8b28bf4,0xdf8ba2f8b8b08b24,0xf08b28b2017f0b61,0x52f00d1df0909036,0xaaf0b09f1df03030,0xdf2bf00b11fab0ab,0xf8b1b8081b8b0382,0xf011f1e088ff3fb5,0x571df02b01b2e071,0xb2e09cf011f003f0,0x11f0cbf056f02b01,0xf1b11f05f1b9af00,0xb471df11fc71df11,0xf2bf0f3fb5f01b01,0xdf1b9f0df7f0df69,0x1ab190b983f1bd71,0xbab1999fe1df1313,0xf22dfabab1652dfa,0xab18babab18abab1,0x32dfabab1572dfab,0xf6e90b2e9381df90,0x481df1e0b6e9141d,0xa8f13b14b1051df1,0xe0bab3e0b1fc0df1,0xcf681df4b3b3b4b4,0xb4b3b4b71faf0dfa,0x31e0b4b19191ab13,0xbab1752dfabab10b,0xbab18abab1d22dfa,0xab1672dfabab18ba,0xb1e0b1331e22dfab,0x4b14b14b14b14b14,0xdf350f0e0b30e0b1,0x3a81df34b34b3151,0x4b4e0bab3e0b3abf,0x9cff5fc81dfdaf1e,0xb14b19191ab11e4b,0xbab0bee1df13131a,0x8babab18abab11e0,0xfabab1772dfabab1,0xe0bab0b0b1e1c22d,0xb14b14b14b14b150,0xdf150e0bab0b0b14,0x1d81df14b14b1251,0xab2e0bab0e0b1bbf,0x1df54b54b5ab5e0b,0x191ab11e4b9af5e8,0xe1df13131ab14b19,0x52dfabab10bab0bd,0x10e0b922dfabab18,0xdfabab1872dfabab,0x11b12b1e0b1e1b22,0xb14b14b14b218b2,0x14b218b211b12b1e,0xab4e0b12d0df1d7f,0xdf8b28b4b8b24e0b,0x24b8b21b42f1b091,0xb14b19191ab18b8b,0xbab0bce1df13131a,0x782df952df0eab10,0xab114f722df0eab1,0xe10e0b8babab18ab,0x4b14b14b14b1e0b1,0x191df1e0b14b14b1,0x1df14b14b1351df1,0xb0bab2e0b126f129,0xe4b0e0bab3e0bab0,0x71dfdf0dfe7f93f1,0xab30b31e9391e4b4,0x333a52df3330b333,0x338b3338333522df,0x39622df333972df3,0xdf1e3e9fae303fe9,0x990df13b12101990,0xf7f03b021990df1,0x9393333b23b2027f,0x33ab30b1e3bc1df3,0x3383334f1df330b3,0xdf333a72df3338b3,0x21210101e11e3422,0xdf7e3160f1f91df1,0x16161210155e3451,0xa1df20505050216,0x1df3393991e390f2,0xab330b1e3ac1df9c,0xf3330b0b1e3d82df,0x338b33b6f333b52d,0xe3322df333b72df3,0x1faf121210101e11,0x38bbe3970df3141f,0x12101970df1e30bf,0x21970df1970df18b,0xf8b2067f035f08b0,0xdf39393338b8b225,0xb333ab30b1e38c1,0xdf1e3882df59f1e3,0xb3338333bf1dfaf1,0x11e3ca1df338f338,0x1da1df121210101e,0xdf33551df5e31b0f,0x1370df8af7e3ea1,0x70df1370df1cb121,0x79f0fa1df02b0213,0x1e93987f20b1df20,0x1bf00b1ab1ab10b1,0x1df1e31df0f52df1,0xc1df8b182818b2db,0xf54fc72df13c1df0,0xf3e931e9eb1df1f1,0xc1df99f9f6e9381d,0x3232303031311e94,0x5d0df36c1df5c1df,0x4f1210124fca1df3,0xf03b02124f124f12,0x93b23b2089f07c1d,0x1df030301bf0946f,0x990b0ab5ab00b56b,0x28f58b083b808b59,0xcb1df070f5d72df0,0x2e04b067e946f9e9,0x6d0df0a3f03b02b,0xb64b62b3b3b65005,0xb0c4f5dd0503b054,0x328b298b93b2b3b2,0xbab2ab8b0b23b232,0xb8b8b23b8b8b20b8,0x8b8b23b8b8b29993,0x1e9ecf9998bde93b,0x6f2e21b22b24b24b,0xb24b1b1b4b2c3f2c,0xb8b21e4b8b28b3b8,0xb21bd4f1b7d1df28,0xdf1c1df951f98b28,0xf3891df3bd1df3c1,0xb4b0bad5b1df4b1d,0x8fcc1df0badab4ba,0xf36f4af062df58f2,0x8b4d1df8b1df7b1d,0x83b582df83e1df3b,0x940f8bab1df9b1df,0x9341df9e94c1df1e,0x4bad9951f5e9ecf9,0x51df55f8d1dfad4b,0xf3b3b9d1dff91df6,0xfc8f1e1dfad1dffa,0x3b4b4bad4badda1d,0xd1df4bad4bad4b3b,0xdf78fb3f75f3b3bc,0xa9f3b68f571df401,0x30909bf0901bf03b,0xb02b2e0481df0603,0x1df00c1f08d1df02,0xab5ab00b5f51df75,0x8b085808b53330b0,0xf073f5e72df074f5,0x4f33350f363b1d,0x1df32b32b33751df,0xdf650053ad0df32f,0x1df65f1df62b63f1,0xbf57f1df05050519,0x28b297f2b3bf2b0d,0x24b233292d91df29,0x9d1df2e21b22b24b,0xab8b0b288b22f2f2,0x62df8b8b20b8bab2,0xb23333a1df8b8b21,0x2b1df8b8b248f8b8,0xb32b96f34b396fcb,0xdffcf338b28b3331,0x96fea1df3f6f3202,0x8b402df8b24b1b1b,0x8b24b96f4b96f8b2,0x8b21bebf1b3af28b,0x91c3c1df2c1df8b2,0x1df91cc91dfb91df,0xd1ce9f336c1df5c,0x41df1ca3f1ca8f1c,0x1df1ce4f1cc6f1c4,0xfd5f72f1c32f1cad,0x15fabb02df0b0d29,0xdf74f0f1df0b0dab,0x52fe41df362dfe02,0xb002df2a1df1a1df,0x82df8812df112df8,0xb9a1df8a1df86cf6,0x81df30d333aa1df8,0x1df912df32f1df3a,0xf3202dffcf36af85,0xfa12df330bf3e21d,0xdf02df0d33d5f72,0x7f0d212df0dd81df,0x19f291df0d5bf0dd,0x2df8cf231df312df,0xf56f901df612dfd0,0xdf221df712df012d,0x3934b31e0b1e3931,0x4b14b12121010933,0xb0b9e32e0b31e0b1,0x2df35e0bab2e0b30,0x38b333861df33313,0xdf333232df333833,0x332df02b0233de0,0xb261e24b24b2047f,0x592d41df2928b224,0x213f2cd1df2e21b2,0x761df2328b224b26,0x82f219f2e21b2532,0x5ab20b8bab8b0b22,0x8b25e60df66e60df,0xb288b8b4b64b628b,0x8b2282df8b8b28b8,0xe8b432df8bcaf8b,0xf8b28b21b51b58b2,0xdfcc6ccf7fcc7c1d,0xb41df9cc28f56681,0xdf50afcc595c41df,0xfccb3fcc1afcc7d1,0xf56daf332df6cc64,0xc7f561df3b32df74,0x62f3af57af45f535,0x53fd02df35ff21df,0xb6ab60b5fa1dfc5f,0xf6f32df65665ab50,0xf593f6442df6091d,0x858042df8b54cf06,0xbaff3fb5f8bd61df,0x42dfb61df5142df5,0xf06f5842df742df5,0xf642dfd32dff3fb5,0x101e11e3a31dfc9,0x2129333933d1df31,0x304f3e3161f155f1,0x1f70df1e3912df9e,0xb12ab30b3330b310,0xf31f70df1f70df1c,0x7f045f01b023f51d,0x62df33383338b305,0x62df233e11df3332,0x101e0b1e1b31df24,0xb11b91ab1914b110,0x10101e0b14b14b12,0x2b11b31ab131eaf1,0xb3e0b1e5f1f02df1,0x606068e0bab0b0ba,0xab18abab18bab060,0x11dfabab1562dfab,0xb1e24b1b4b1bab1f,0x928b221b22b24b24,0x23f268f1e292a7f2,0x8b221b22b24b2cb2,0x12df1e2327cf232,0x4b1b1b240df292f2,0xb2ab20b8bab8b0b2,0x240df4b240df28b8,0xdf8be62df8b8b24b,0x32df28b8b28b2331,0x8b81e8b21b2cf1bd,0x11e30e8b2662df8b,0x3933b3121210101e,0xe38b7e313b13b933,0x3330b318121014b8,0x3080214b14bab30b,0xf062fa5f2e3832df,0x85cf28823830311d,0x33621df333a62df3,0x3b13b0bab1e0b1e1,0xb1913b118813b8b1,0xbab1e0b13b13b91a,0xf8b1e51df13f1df0,0xab802df11881402d,0xdfab31ab131902df,0xb17e0df1212dfba1,0xb0b0bab3e0bab2e0,0x4f8b8888bab2e0ba,0x1a32dfab932dfabf,0xdfabf61dfabab1ab,0x99fc62dff32df071,0x77f8b888b0e0b05f,0xe8fabab1b62dfab8,0x8b2e03b03b1e0ab1,0xb03b9080903b0080,0x808b2e04b04b03,0x312df308030a02df,0x8888b4b004b0d3f0,0xab80b0ab00b84b8b,0x888b432df8b1e4b,0x1df0142df8b8b08b,0x2df888b88b888051,0x1e11e3802af880d6,0x3f11e1df12121010,0x939e1df38e1df316,0xe3a12dfbe3939333,0xdf1cb12101070df4,0x3330b31070df1070,0xdf053f02b02ab30b,0x1df2e3c42df30711,0xb3c31df2082df2f7,0xe0b1e1329f382e38,0x14b14b14b14b14b1,0xe0b91ab1914b114b,0x14b1161df15f1df1,0x12df1149f15bf14b,0xbabbe0b31ab131f,0x2df442df1e4bab0b,0xdfabc71df811df18,0x81dfabab1ab1d42,0xabab1ab18bab1e4b,0xacf09c1e00e0b8,0x2b01b0941df00dd,0x90ae1df00b4f078f,0xc81df09c90b1f0,0x1b0361df007f1df,0xdf0094f0612df02b,0x9c9c30c0f030022,0xcc62df1be81df9c0,0xce7f9c182df9c1b9,0xb0ab00ba22df0b9,0x1b01bdcfccfabbcf,0x842df742df542df0,0xbfbaf02bf0c2f16f,0xbd31df1b482df1b2,0xcf16f81b8b0808b1,0xb8b8888b9e3bc2f4,0x98889898f83b82e3,0xdf462df3bf1e4b98,0xf8b8888b0a1df261,0xe0df082df712df25,0xe3f8122df80b1dfc,0x1e4b1b1df8388838,0xb80b82e4b8b8888b,0x2df8b888bab80b8a,0x8d71dfb9f482df64,0xb8b181df2e8e42df,0xe8b2e88b8b662df8,0]) n40_cfg n40_l8 n40_len8 rfl (by decide +kernel)
def n40_d9 : List (List Nat) := n40_d9_0
theorem n40_l9 : LevelN true n40_T 9 n40_d9 := n40_l9_0
def n40_x9 := toC16 n40_d9
set_option maxHeartbeats 0 in
theorem n40_len9 : 41 = n40_d9.length := by decide +kernel
def n40_d10_0 := decStates xRoots6 wBank 10 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l10_0 : LevelN true n40_T 10 n40_d10_0 := levelStep_fast (nl := 41) (nx := n40_x9) (decHints n40_P 60 [0xf970f90b931f941f,0xf9c0f951f9d0f9b0,0xb10f22f0b96d9c1,0xf32f02f54f33ff2f,0x7db4f12f03f21f23,0xf0be0f0b43f0b60f,0xf0b84f0bd1f0ba0,0x64ff1f00f63f13f3,0xf07f61f80fb1f73f,0xe1fe2]) n40_cfg n40_l9 n40_len9 rfl (by decide +kernel)
def n40_d10 : List (List Nat) := n40_d10_0
theorem n40_l10 : LevelN true n40_T 10 n40_d10 := n40_l10_0
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 11 := lowSearch n40_B n40_l10 (by decide +kernel)

def raw : Nat := 4304098443708133376
def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n40_T) (V := 13) (p0 := 24) (p1 := 58) (p2 := 59) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n40_B n40_L h hlt

end PEqualNP.Outside.V_meta_129271__k13

theorem PEqualNP.Outside.V_meta_129271__k13 :
  (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4304098443708133376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4304098443708133376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129271__k13.upper, PEqualNP.Outside.V_meta_129271__k13.lower⟩
