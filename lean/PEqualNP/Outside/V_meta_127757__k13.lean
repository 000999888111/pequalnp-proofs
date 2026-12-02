import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127757__k13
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


def w0 : Nat := 0xcccccccc

def w1 : Nat := 0xff00ff00

def w2 : Nat := 0xffff0000

def w3 : Nat := 0xff000000ff00

def w4 : Nat := 0xfff00000fff0

def w5 : Nat := 0x44004400440044

def w6 : Nat := 0xaa00aa00aa00aa

def w7 : Nat := 0xcc00cc00cc00cc

def w8 : Nat := 0xee00ee00ee00ee

def w9 : Nat := 0xf000f000f000f0

def w10 : Nat := 0xf0f0f000f0f0f0

def w11 : Nat := 0xfa00fa00fa00fa

def w12 : Nat := 0xfa00fafafafafa

def w13 : Nat := 0xffffff00000000

def w14 : Nat := 0xffffff00cccccc

def w15 : Nat := 0x202020202020202

def w16 : Nat := 0x404040404040404

def w17 : Nat := 0x500050005000500

def w18 : Nat := 0x505050500000000

def w19 : Nat := 0x505050504040404

def w20 : Nat := 0x808080808080808

def w21 : Nat := 0xa000a000a000a00

def w22 : Nat := 0xa0a0a0a0a0a0a0a

def w23 : Nat := 0xa0a0a0a0f0a0f0a

def w24 : Nat := 0xc000c000c000c00

def w25 : Nat := 0xc0c0c0c0c0c0c0c

def w26 : Nat := 0xccc0ccc0ccc0ccc

def w27 : Nat := 0xe0e0e0e0e0e0e0e

def w28 : Nat := 0xeee0eee0eee0eee

def w29 : Nat := 0xf000f0000000000

def w30 : Nat := 0xf000f000f000f00

def w31 : Nat := 0xf0a0f0a0a0a0a0a

def w32 : Nat := 0xf0a0f0a0f0a0f0a

def w33 : Nat := 0xf0e0f0e0f0e0f0e

def w34 : Nat := 0xf0f0f0f00000000

def w35 : Nat := 0xf0f0f0f0a0a0a0a

def w36 : Nat := 0xf0f0f0f0c0c0c0c

def w37 : Nat := 0x1010101010101010

def w38 : Nat := 0x10f010f010f010f0

def w39 : Nat := 0x1100110011001100

def w40 : Nat := 0x1110111011101110

def w41 : Nat := 0x11ee11ee11ee11ee

def w42 : Nat := 0x1e1e1e1e1e1e1e1e

def w43 : Nat := 0x2020202020202020

def w44 : Nat := 0x2222222222222222

def w45 : Nat := 0x2232223222322232

def w46 : Nat := 0x2322232223222322

def w47 : Nat := 0x2a2a2a2a2a2a2a2a

def w48 : Nat := 0x2c2c2c2c2c2c2c2c

def w49 : Nat := 0x3030303030303030

def w50 : Nat := 0x3030f0f03030f0f0

def w51 : Nat := 0x30f030f030f030f0

def w52 : Nat := 0x3222322232223222

def w53 : Nat := 0x3232323232323232

def w54 : Nat := 0x3300330033003300

def w55 : Nat := 0x3300ff003300ff00

def w56 : Nat := 0x3302330233023302

def w57 : Nat := 0x3322332233223322

def w58 : Nat := 0x3330333033303330

def w59 : Nat := 0x3333000033330000

def w60 : Nat := 0x3333333300000000

def w61 : Nat := 0x3c3c3c3c3c3c3c3c

def w62 : Nat := 0x4040404040404040

def w63 : Nat := 0x4400440044004400

def w64 : Nat := 0x4444444444444444

def w65 : Nat := 0x4c0c4c0c4c0c4c0c

def w66 : Nat := 0x4c4c4c4c4c4c4c4c

def w67 : Nat := 0x5050505050505050

def w68 : Nat := 0x5050505055505550

def w69 : Nat := 0x50f050f050f050f0

def w70 : Nat := 0x5450545054505450

def w71 : Nat := 0x5454545454545454

def w72 : Nat := 0x5500550000000000

def w73 : Nat := 0x5500550055005500

def w74 : Nat := 0x5550555050505050

def w75 : Nat := 0x5550555055505550

def w76 : Nat := 0x5555000055550000

def w77 : Nat := 0x5555555500000000

def w78 : Nat := 0x5555555544444444

def w79 : Nat := 0x5555555550505050

def w80 : Nat := 0x5a5a5a5a5a5a5a5a

def w81 : Nat := 0x6666666666666666

def w82 : Nat := 0x7070707070707070

def w83 : Nat := 0x7350735073507350

def w84 : Nat := 0x7676767676767676

def w85 : Nat := 0x8080808080808080

def w86 : Nat := 0x8888888888888888

def w87 : Nat := 0x888c888c888c888c

def w88 : Nat := 0x88cc88cc88cc88cc

def w89 : Nat := 0x8a8a8a8a8a8a8a8a

def w90 : Nat := 0x8c8c8c8c8c8c8c8c

def w91 : Nat := 0xa0a0a0a0a0a0a0a0

def w92 : Nat := 0xa0aaa0aaa0aaa0aa

def w93 : Nat := 0xa0f0a0f0a0f0a0f0

def w94 : Nat := 0xa2a2a2a2a2a2a2a2

def w95 : Nat := 0xa8a8a8a8a8a8a8a8

def w96 : Nat := 0xa8fca8fca8fca8fc

def w97 : Nat := 0xaa00aa00aa00aa00

def w98 : Nat := 0xaa00aa00af00af00

def w99 : Nat := 0xaa00aa00ff00ff00

def w100 : Nat := 0xaaa0aaa0aaa0aaa0

def w101 : Nat := 0xaaaa0000ffff0000

def w102 : Nat := 0xaaaaaaaaaaaaaaaa

def w103 : Nat := 0xaaaaaaaaffaaffaa

def w104 : Nat := 0xaaaaaaaaffffaaaa

def w105 : Nat := 0xaaaaffff00000000

def w106 : Nat := 0xaaeeaaeeaaeeaaee

def w107 : Nat := 0xaafaaafaaafaaafa

def w108 : Nat := 0xae00ae00ae00ae00

def w109 : Nat := 0xaeaeaeaeaeaeaeae

def w110 : Nat := 0xaf00af00aa00aa00

def w111 : Nat := 0xaf8caf8caf8caf8c

def w112 : Nat := 0xafaaafaaaaaaaaaa

def w113 : Nat := 0xafaaafaaafaaafaa

def w114 : Nat := 0xafafafafaaaaaaaa

def w115 : Nat := 0xb0b0b0b0b0b0b0b0

def w116 : Nat := 0xbabababababababa

def w117 : Nat := 0xbbaabbaabbaabbaa

def w118 : Nat := 0xbbbabbbabbbabbba

def w119 : Nat := 0xc0c0c0c0c0c0c0c0

def w120 : Nat := 0xc0ccc0ccc0ccc0cc

def w121 : Nat := 0xc8c8c8c8c8c8c8c8

def w122 : Nat := 0xcc00cc00cc00cc00

def w123 : Nat := 0xcc88cc88cc88cc88

def w124 : Nat := 0xcccc0000cccc0000

def w125 : Nat := 0xcccccccccccccccc

def w126 : Nat := 0xccfcccfcccfcccfc

def w127 : Nat := 0xcdcdcdcdcccccccc

def w128 : Nat := 0xcfcfcfcfcccccccc

def w129 : Nat := 0xd0d0d0d0d0d0d0d0

def w130 : Nat := 0xdcdcdcdcdcdcdcdc

def w131 : Nat := 0xdcfcdcfcdcfcdcfc

def w132 : Nat := 0xddccddccddccddcc

def w133 : Nat := 0xddddddddcccccccc

def w134 : Nat := 0xe0e0e0e0e0e0e0e0

def w135 : Nat := 0xe0eee0eee0eee0ee

def w136 : Nat := 0xeaeaeaeaeaeaeaea

def w137 : Nat := 0xecececececececec

def w138 : Nat := 0xee00ee00ee00ee00

def w139 : Nat := 0xee0eee0eee0eee0e

def w140 : Nat := 0xeeaaeeaaeeaaeeaa

def w141 : Nat := 0xeee0eee0eee0eee0

def w142 : Nat := 0xeeeeeeeeeeeeeeee

def w143 : Nat := 0xeefeeefeeefeeefe

def w144 : Nat := 0xef00ef00ef00ef00

def w145 : Nat := 0xef0eef0eef0eef0e

def w146 : Nat := 0xefeeefeeefeeefee

def w147 : Nat := 0xf000f000f000f000

def w148 : Nat := 0xf000f000f500f500

def w149 : Nat := 0xf000f000ff00ff00

def w150 : Nat := 0xf050f050f050f050

def w151 : Nat := 0xf0e0f0e0f0e0f0e0

def w152 : Nat := 0xf0f00000f3f30000

def w153 : Nat := 0xf0f00000f5f50000

def w154 : Nat := 0xf0f00000ffff0000

def w155 : Nat := 0xf0f0f0f0f0f0f0f0

def w156 : Nat := 0xf0f0f0f0fff0fff0

def w157 : Nat := 0xf0faf0faf0faf0fa

def w158 : Nat := 0xf0fff0ff00000000

def w159 : Nat := 0xf100f100f100f100

def w160 : Nat := 0xf2f2f2f2f2f2f2f2

def w161 : Nat := 0xf300f300f300f300

def w162 : Nat := 0xf4f4f4f4f4f4f4f4

def w163 : Nat := 0xf500f500f000f000

def w164 : Nat := 0xf500f500f500f500

def w165 : Nat := 0xf5f0f5f0f0f0f0f0

def w166 : Nat := 0xf5f0f5f0f5f0f5f0

def w167 : Nat := 0xf5f5f5f5f0f0f0f0

def w168 : Nat := 0xf5f5f5f5f4f4f4f4

def w169 : Nat := 0xf700f700f700f700

def w170 : Nat := 0xf8f8f8f8f8f8f8f8

def w171 : Nat := 0xfa00fa00fa00fa00

def w172 : Nat := 0xfaaafaaafaaafaaa

def w173 : Nat := 0xfac8fac8fac8fac8

def w174 : Nat := 0xfaf0faf0faf0faf0

def w175 : Nat := 0xfafafafa00000000

def w176 : Nat := 0xfafafafac8c8c8c8

def w177 : Nat := 0xfafafafafafafafa

def w178 : Nat := 0xfafffaff00000000

def w179 : Nat := 0xfafffaffaaaaaaaa

def w180 : Nat := 0xfcf0fcf0fcf0fcf0

def w181 : Nat := 0xfcfcfcfcfcfcfcfc

def w182 : Nat := 0xfeeefeeefeeefeee

def w183 : Nat := 0xfef0fef0fef0fef0

def w184 : Nat := 0xfefefefefefefefe

def w185 : Nat := 0xff000000ff000000

def w186 : Nat := 0xff00ff0000000000

def w187 : Nat := 0xff00ff00aa00aa00

def w188 : Nat := 0xff00ff00f000f000

def w189 : Nat := 0xff00ff00ff00ff00

def w190 : Nat := 0xff0aff0aff0aff0a

def w191 : Nat := 0xff0cff0cff0cff0c

def w192 : Nat := 0xff0eff0eff0eff0e

def w193 : Nat := 0xff10ff10ff10ff10

def w194 : Nat := 0xffaaaaaaffaaaaaa

def w195 : Nat := 0xffaaffaaaaaaaaaa

def w196 : Nat := 0xffaaffaafaaafaaa

def w197 : Nat := 0xffaaffaaffaaffaa

def w198 : Nat := 0xffccffcccccccccc

def w199 : Nat := 0xffccffccffccffcc

def w200 : Nat := 0xffeeffeeffeeffee

def w201 : Nat := 0xfff00000fff00000

def w202 : Nat := 0xfff0fff0f0f0f0f0

def w203 : Nat := 0xfff0fff0faf0faf0

def w204 : Nat := 0xfff0fff0fff0fff0

def w205 : Nat := 0xfffafffafafafafa

def w206 : Nat := 0xffff000000000000

def w207 : Nat := 0xffff0000cccc0000

def w208 : Nat := 0xffff0000ffff0000

def w209 : Nat := 0xffffaaaaaaaaaaaa

def w210 : Nat := 0xffffcccccccccccc

def w211 : Nat := 0xfffff0f0fffff0f0

def w212 : Nat := 0xffffffff00000000

def w213 : Nat := 0xffffffffaaaaaaaa

def w214 : Nat := 0xffffffffcccccccc

def w215 : Nat := 0xfffffffff0f0f0f0

def w216 : Nat := 0xfffffffffafafafa

def n4_T : Nat := 0xacacacacacacacac
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,32,0x80]
def n4_QM : List Nat := [1,2,16,64]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n6_T : Nat := 0x1818181818181818
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,16]
def n6_QM : List Nat := [1,2,4,32,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 63 2 6 64 65 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d2_0 : List (List Nat) := [[w86,w142,w155],[w102,w125,w160],[w102,w115,w125],[w102,w137,w155],[w47,w125,w155],[w95,w125,w155],[w53,w102,w155],[w22,w67,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 1) rfl rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 8 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w86,w102,w125,w155],[w102,w125,w142,w155],[w44,w102,w125,w155],[w91,w102,w125,w155],[w102,w125,w155,w177],[w22,w102,w125,w155],[w49,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 8) (nx := n6_x2) (hintWords 16 16 [0xf76dc3a100]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 7 = n6_d3.length := by decide +kernel
def n6_d4_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4_0 : LevelN true n6_T 4 n6_d4_0 :=
  levelStep_fast (nl := 7) (nx := n6_x3) (hintWords 16 16 [0x6cbad5439210]) n6_cfg n6_l3 n6_len3 rfl (by decide +kernel)
def n6_d4 : List (List Nat) := n6_d4_0
theorem n6_l4 : LevelN true n6_T 4 n6_d4 := n6_l4_0
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)

def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,32]
def n8_QM : List Nat := [1,2,16,64,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 31 3 5 32 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w125,w134],[w130,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 2 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w125,w142,w155],[w44,w125,w155],[w91,w125,w155],[w67,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 2) (nx := n8_x1) (hintWords 2 64 [2]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 4 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 4) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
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

def n10_T : Nat := 0x606060606060606
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4]
def n10_QM : List Nat := [1,8,16,32,64,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 63 2 6 64 65 0xfff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d1_0 : List (List Nat) := [[w177,w181],[w22,w25]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1_0 : LevelN true n10_T 1 n10_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_d1 : List (List Nat) := n10_d1_0
theorem n10_l1 : LevelN true n10_T 1 n10_d1 := n10_l1_0
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 2 = n10_d1.length := by decide +kernel
def n10_d2_0 : List (List Nat) := [[w102,w155,w181],[w22,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 2) (nx := n10_x1) (hintWords 2 64 [2]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 2 = n10_d2.length := by decide +kernel
def n10_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 2) (nx := n10_x2) (hintWords 4 32 [0xc6]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x6a206a206a206a2
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n11_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n11_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n11_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s3 : SliceProp true n11_R n11_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n10_B n10_L (by decide +kernel)
def n11_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
  · exact n11_s3
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(2,1,2)]),(1,[]),(0,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(3,[]),(2,[]),(3,[(1,0,2)]),(1,[(1,0,1)]),(1,[(2,0,1),(2,2,3)]),(3,[(2,0,2)]),(3,[(2,1,2),(2,0,2)]),(2,[(2,0,1)]),(3,[(2,0,2),(2,1,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(3,0,2)]),(1,[(1,1,2)]),(2,[(0,0,2)]),(1,[(3,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,5,7,9,10],[0,2,3,4,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,32,0x80,0x200,0x400]
def n11_QM : List Nat := [1,4,8,16,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 20 20 2047 5 11 2048 0x100200400801 0x7fffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d2_0 : List (List Nat) := [[w25,w109,w164],[w25,w94,w164]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2_0 : LevelN true n11_T 2 n11_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [11]) n11_cfg (LevelN_nil true n11_T 1) rfl rfl (by decide +kernel)
def n11_d2 : List (List Nat) := n11_d2_0
theorem n11_l2 : LevelN true n11_T 2 n11_d2 := n11_l2_0
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 2 = n11_d2.length := by decide +kernel
def n11_d3_0 : List (List Nat) := [[w21,w25,w102,w189],[w22,w25,w102,w190],[w22,w25,w102,w164],[w25,w102,w164,w189],[w25,w102,w164],[w22,w25,w109,w189],[w22,w25,w94,w189],[w25,w30,w97,w102],[w25,w102,w166,w189],[w25,w102,w155,w169],[w25,w102,w108,w155],[w16,w94,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 2) (nx := n11_x2) (hintWords 32 12 [0x4d5b462eb45ad29]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_d3_1 : List (List Nat) := [[w25,w30,w102,w161],[w25,w92,w102,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_1 : LevelN true n11_T 3 n11_d3_1 :=
  levelStep_fast (nl := 2) (nx := n11_x2) (hintWords 2 64 []) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_d3 : List (List Nat) := (n11_d3_0 ++ n11_d3_1)
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := (LevelN_append n11_l3_0 n11_l3_1)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 14 = n11_d3.length := by decide +kernel
def n11_d4_0 : List (List Nat) := [[w102,w125,w155,w171,w189],[w21,w102,w125,w155,w189],[w22,w102,w125,w155,w190],[w22,w102,w125,w155,w164],[w102,w125,w155,w164,w189],[w102,w125,w155,w164],[w22,w25,w102,w189],[w22,w30,w102,w125,w189],[w102,w125,w155,w174,w189],[w25,w97,w102,w155,w189],[w30,w97,w102,w125,w155],[w102,w125,w155,w166,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 :=
  levelStep_fast (nl := 14) (nx := n11_x3) (hintWords 32 12 [0x62aea558b54d122,0xb56833043862529,0xdd0cf509add6717,0x4f362]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4_1 : List (List Nat) := [[w25,w73,w102,w155,w189],[w20,w25,w102,w155,w189],[w25,w102,w109,w155,w189],[w16,w25,w102,w155,w189],[w25,w94,w102,w155,w189],[w24,w25,w102,w155,w189],[w25,w102,w155,w161,w189],[w25,w30,w102,w189],[w92,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_1 : LevelN true n11_T 4 n11_d4_1 :=
  levelStep_fast (nl := 14) (nx := n11_x3) (hintWords 64 10 [0x7810d974020c19c,0x1245a0437df100,0x6854800040801,0x2101b]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4 : List (List Nat) := (n11_d4_0 ++ n11_d4_1)
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := (LevelN_append n11_l4_0 n11_l4_1)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 21 = n11_d4.length := by decide +kernel
def n11_d5_0 : List (List Nat) := [[w102,w125,w155,w177,w189],[w22,w102,w125,w155,w189],[w97,w102,w125,w155,w189],[w73,w102,w125,w155,w189],[w25,w102,w155,w189],[w30,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 :=
  levelStep_fast (nl := 21) (nx := n11_x4) (hintWords 64 10 [0x1881c2082082182,0x85094084042088,0x5950821010440c6,0x1820866585c5145,0x15b19a18410428a,0x8655c18e041385,0x14539d382145082,0x9f09008108209e,0x320405082085086,0x250410648e2845,0x1d19a186186980,0x959c6000186800,0x1461454c1053a02,0x1a71934d315e6c6,0x5145]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 6 = n11_d5.length := by decide +kernel
def n11_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l6_0 : LevelN true n11_T 6 n11_d6_0 :=
  levelStep_fast (nl := 6) (nx := n11_x5) (hintWords 32 12 [0xb94b63568608421,0x298252843808421,0x325]) n11_cfg n11_l5 n11_len5 rfl (by decide +kernel)
def n11_d6 : List (List Nat) := n11_d6_0
theorem n11_l6 : LevelN true n11_T 6 n11_d6 := n11_l6_0
def n11_x6 := toC16 n11_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len6 : 1 = n11_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 7 :=
  lowSearch n11_B n11_l6 (by decide +kernel)

def n13_T : Nat := 0xaac0aac0aac0aac0
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n13_B n4_B n4_L (by decide +kernel)
def n13_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n13_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x2e2e2e2e2e2e2e2e
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,32]
def n14_QM : List Nat := [1,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d2_0 : List (List Nat) := [[w102,w125,w155]]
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

def n16_T : Nat := 0xaea0aea0aea0aea
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := []
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by simp [n16_Z]
def n16_C : List (Nat × List (Nat × Nat × Nat)) := []
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n16_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)

def n18_T : Nat := 0x3ca03ca03ca03ca
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n18_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n18_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n18_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n18_B n4_B n4_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false),(0xff,3,[1,0,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,64,0x80,0x100,0x200]
def n18_QM : List Nat := [1,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x333020333010303,0x218127621541]) n18_cfg (LevelN_nil true n18_T 4) rfl rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x3e3e3e3e3e3e3e3e
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,16,32]
def n19_QM : List Nat := [1,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 7 5 3 8 0x1249 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w125,w160]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w125,w142,w155],[w22,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [1]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0xefa0efa0efa0efa
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n20_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n20_B n19_B n19_L (by decide +kernel)
def n20_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n20_s0
  · exact n20_s1
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n20_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4_0 : LevelN true n20_T 4 n20_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x14e4]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_d4 : List (List Nat) := n20_d4_0
theorem n20_l4 : LevelN true n20_T 4 n20_d4 := n20_l4_0
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)

def n21_T : Nat := 0xacfcacfcacfcacfc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n14_B n14_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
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

def n22_T : Nat := 0x3e003e003e003e
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n22_B n10_B n10_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,16,32]
def n22_QM : List Nat := [1,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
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

def n23_T : Nat := 0x3eee2e003eee2e
def n23_R : List Nat := [0,1,2,3,4]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n23_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xf0f0f0f0,6,[0,3,1,4],false) :=
  mkSlice (w := 4) n23_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n23_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n23_B n22_B n22_L (by decide +kernel)
def n23_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,5,[0,4,1,2],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(0,[]),(1,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(2,1,2)]),(0,[(3,2,3)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,2,3,5,9,10,11,13,14,15,17,18,19,20,21],[0,4,6,7,8,12,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,4,8,32,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n23_QM : List Nat := [1,16,64,0x80,0x100,0x1000,0x10000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d7_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l7_0 : LevelN true n23_T 7 n23_d7_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x212213333222222,0x3170061541333320,0x900130031833]) n23_cfg (LevelN_nil true n23_T 6) rfl rfl (by decide +kernel)
def n23_d7 : List (List Nat) := n23_d7_0
theorem n23_l7 : LevelN true n23_T 7 n23_d7 := n23_l7_0
def n23_x7 := toC16 n23_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len7 : 1 = n23_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 8 :=
  lowSearch n23_B n23_l7 (by decide +kernel)

def n28_T : Nat := 0x88fa88fa88fa88fa
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n28_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 1 = n28_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 :=
  lowSearch n28_B n28_l3 (by decide +kernel)

def n31_T : Nat := 0xeac8eac8eac8eac8
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n31_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n32_T : Nat := 0x8888f8a88888f8a8
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n32_B n28_B n28_L (by decide +kernel)
def n32_Z : List SliceD := [(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[3,5,7,11,12,13,14,15,19,23,27,31],[0,1,2,4,6,8,9,10,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n32_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d4_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4_0 : LevelN true n32_T 4 n32_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n32_cfg (LevelN_nil true n32_T 3) rfl rfl (by decide +kernel)
def n32_d4 : List (List Nat) := n32_d4_0
theorem n32_l4 : LevelN true n32_T 4 n32_d4 := n32_l4_0
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 1 = n32_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 5 :=
  lowSearch n32_B n32_l4 (by decide +kernel)

def n35_T : Nat := 0xbb80bb80bb80bb8
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n35_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)]),(1,[(2,0,1),(1,2,3)]),(1,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[],[2]],[3,4,5,7,8,9,11],[0,1,2,6,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,16,32,0x80,0x100,0x200,0x800]
def n35_QM : List Nat := [1,2,4,64,0x400,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w102,w125,w155,w191]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w102,w125,w155,w181,w189],[w7,w102,w125,w155,w189],[w102,w125,w155,w189,w204]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 16 16 [0x2628104]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 3 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 3) (nx := n35_x4) (hintWords 16 16 [0x7230032002100000,0x329238a32b]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

def n36_T : Nat := 0x28a028a028a028a
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,0x80,0x200]
def n36_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0x9898989898989898
def n37_R : List Nat := [0,1,2]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,0x80]
def n37_QM : List Nat := [1,2,4,32,64]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 31 3 5 32 0x421 0x7fff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d1_0 : List (List Nat) := [[w53,w102]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l1_0 : LevelN true n37_T 1 n37_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n37_cfg (LevelN_nil true n37_T 0) rfl rfl (by decide +kernel)
def n37_d1 : List (List Nat) := n37_d1_0
theorem n37_l1 : LevelN true n37_T 1 n37_d1 := n37_l1_0
def n37_x1 := toC16 n37_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len1 : 1 = n37_d1.length := by decide +kernel
def n37_d2_0 : List (List Nat) := [[w102,w125,w177],[w49,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2_0 : LevelN true n37_T 2 n37_d2_0 :=
  levelStep_fast (nl := 1) (nx := n37_x1) (hintWords 2 64 [0]) n37_cfg n37_l1 n37_len1 rfl (by decide +kernel)
def n37_d2 : List (List Nat) := n37_d2_0
theorem n37_l2 : LevelN true n37_T 2 n37_d2 := n37_l2_0
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 2 = n37_d2.length := by decide +kernel
def n37_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 2) (nx := n37_x2) (hintWords 4 32 [0x6c]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)

def n38_T : Nat := 0x89a889a889a889a8
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n38_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n38_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n38_B n19_B n19_L (by decide +kernel)
def n38_Z : List SliceD := [(0x3333,5,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(2,[(1,0,1)]),(0,[(1,0,1)]),(1,[(3,0,2)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(0,[(2,0,1),(2,2,3)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(0,[(3,0,2)]),(1,[(1,0,2),(3,1,3)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[3,5,7,8,11,15],[0,1,2,4,6,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [8,32,0x80,0x100,0x800,0x8000]
def n38_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x1000,0x2000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 14 14 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w22,w56,w102,w155],[w97,w102,w131,w189],[w46,w102,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xc53]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 3 = n38_d3.length := by decide +kernel
def n38_d4_0 : List (List Nat) := [[w22,w102,w125,w177,w189],[w102,w125,w155,w171,w189],[w17,w102,w125,w155,w189],[w21,w102,w125,w155,w189],[w22,w102,w125,w155,w190],[w22,w102,w125,w155,w164],[w102,w125,w155,w164,w189],[w102,w125,w155,w164],[w22,w30,w102,w125,w189],[w97,w102,w125,w174,w189],[w102,w125,w155,w174,w189],[w102,w125,w174,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 3) (nx := n38_x3) (hintWords 16 16 [0x2288587e53535330,0xa3aa0]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4_1 : List (List Nat) := [[w69,w97,w102,w125,w189],[w73,w97,w102,w125,w155],[w30,w97,w102,w125,w155],[w102,w125,w155,w166,w189],[w102,w113,w125,w155,w189],[w92,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_1 : LevelN true n38_T 4 n38_d4_1 :=
  levelStep_fast (nl := 3) (nx := n38_x3) (hintWords 32 12 [0xa0128005015e3,7]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_d4 : List (List Nat) := (n38_d4_0 ++ n38_d4_1)
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := (LevelN_append n38_l4_0 n38_l4_1)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 18 = n38_d4.length := by decide +kernel
def n38_d5_0 : List (List Nat) := [[w102,w125,w155,w177,w189],[w22,w102,w125,w155,w189],[w97,w102,w125,w155,w189],[w73,w102,w125,w155,w189],[w30,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 18) (nx := n38_x4) (hintWords 32 12 [0x204810100003800,0x20213c0370084,0x988429440e098c1,0xb00c601800702b4,0xd4738b802948442,0x48929d884216c00,0x43a00ad6110b82,0x295625ac4216c5b,0x20b5a1fc3d1,0x406880d172c0,0]) n38_cfg n38_l4 n38_len4 rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 5 = n38_d5.length := by decide +kernel
def n38_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l6_0 : LevelN true n38_T 6 n38_d6_0 :=
  levelStep_fast (nl := 5) (nx := n38_x5) (hintWords 32 12 [0x8885003dc008421,0x84411042008420,0x90040]) n38_cfg n38_l5 n38_len5 rfl (by decide +kernel)
def n38_d6 : List (List Nat) := n38_d6_0
theorem n38_l6 : LevelN true n38_T 6 n38_d6 := n38_l6_0
def n38_x6 := toC16 n38_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len6 : 1 = n38_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 7 :=
  lowSearch n38_B n38_l6 (by decide +kernel)

def n39_T : Nat := 0x8282828282828282
def n39_R : List Nat := [0,1,2]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,0x80]
def n39_QM : List Nat := [1,4,8,16,32,64]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 63 2 6 64 65 0xfff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d1_0 : List (List Nat) := [[w22,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l1_0 : LevelN true n39_T 1 n39_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 0) rfl rfl (by decide +kernel)
def n39_d1 : List (List Nat) := n39_d1_0
theorem n39_l1 : LevelN true n39_T 1 n39_d1 := n39_l1_0
def n39_x1 := toC16 n39_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len1 : 1 = n39_d1.length := by decide +kernel
def n39_d2_0 : List (List Nat) := [[w86,w102,w155],[w22,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l2_0 : LevelN true n39_T 2 n39_d2_0 :=
  levelStep_fast (nl := 1) (nx := n39_x1) (hintWords 2 64 [0]) n39_cfg n39_l1 n39_len1 rfl (by decide +kernel)
def n39_d2 : List (List Nat) := n39_d2_0
theorem n39_l2 : LevelN true n39_T 2 n39_d2 := n39_l2_0
def n39_x2 := toC16 n39_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len2 : 2 = n39_d2.length := by decide +kernel
def n39_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 2) (nx := n39_x2) (hintWords 4 32 [0x6c]) n39_cfg n39_l2 n39_len2 rfl (by decide +kernel)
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

def n40_T : Nat := 0x8686868686868686
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[],[0]],[1,2,7],[0,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,0x80]
def n40_QM : List Nat := [1,8,16,32,64]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 31 3 5 32 0x421 0x7fff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d1_0 : List (List Nat) := [[w27,w86],[w22,w90],[w81,w134],[w84,w155],[w48,w102],[w61,w116]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1_0 : LevelN true n40_T 1 n40_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_d1 : List (List Nat) := n40_d1_0
theorem n40_l1 : LevelN true n40_T 1 n40_d1 := n40_l1_0
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 6 = n40_d1.length := by decide +kernel
def n40_d2_0 : List (List Nat) := [[w102,w125,w155],[w86,w142,w155],[w102,w125,w134],[w27,w102,w125],[w22,w67,w125],[w102,w130,w155],[w89,w125,w155],[w22,w82,w125],[w81,w102,w155],[w27,w86,w102],[w81,w86,w155],[w81,w142,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 6) (nx := n40_x1) (hintWords 8 21 [0x11e40]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2_1 : List (List Nat) := [[w86,w134,w142],[w86,w155,w184],[w27,w86,w142],[w27,w86,w155],[w27,w86],[w86,w109,w155],[w22,w25,w86],[w27,w44,w102],[w22,w62,w125],[w102,w129,w181],[w44,w71,w155],[w91,w125,w136]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_1 : LevelN true n40_T 2 n40_d2_1 :=
  levelStep_fast (nl := 6) (nx := n40_x1) (hintWords 16 16 [0xa341a017000302]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2_2 : List (List Nat) := [[w89,w119,w125],[w61,w102,w125],[w61,w102,w155],[w89,w155,w181],[w22,w109,w125],[w22,w90,w102],[w22,w90,w155],[w22,w80,w125],[w49,w61,w102],[w22,w67,w130],[w22,w67,w90],[w22,w90,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_2 : LevelN true n40_T 2 n40_d2_2 :=
  levelStep_fast (nl := 6) (nx := n40_x1) (hintWords 16 16 [0x1b5177]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2_3 : List (List Nat) := [[w22,w90]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_3 : LevelN true n40_T 2 n40_d2_3 :=
  levelStep_fast (nl := 6) (nx := n40_x1) (hintWords 2 64 []) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2 : List (List Nat) := ((n40_d2_0 ++ n40_d2_1) ++ (n40_d2_2 ++ n40_d2_3))
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := (LevelN_append (LevelN_append n40_l2_0 n40_l2_1) (LevelN_append n40_l2_2 n40_l2_3))
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 37 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w86,w102,w125,w155],[w102,w125,w142,w155],[w44,w102,w125,w155],[w91,w102,w125,w155],[w102,w125,w155,w177],[w22,w102,w125,w155],[w49,w102,w125,w155],[w44,w86,w125,w155],[w85,w102,w125,w155],[w102,w125,w155,w170],[w20,w102,w125,w155],[w82,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 37) (nx := n40_x2) (hintWords 64 10 [0x40a46a840c2041,0xb07ac6]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3_1 : List (List Nat) := [[w86,w102,w142,w155],[w86,w142,w155],[w86,w102,w155,w181],[w22,w86,w125,w155],[w44,w102,w142,w155],[w102,w125,w134,w142],[w102,w125,w134,w155],[w102,w125,w134],[w102,w125,w155,w184],[w27,w102,w125,w142],[w27,w102,w125,w155],[w27,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_1 : LevelN true n40_T 3 n40_d3_1 :=
  levelStep_fast (nl := 37) (nx := n40_x2) (hintWords 64 10 [0x3503ce34c2ca248,0x343313001487d86,0x4d0b893d3e0e083,56]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3_2 : List (List Nat) := [[w37,w102,w125,w155],[w43,w102,w125,w155],[w102,w125,w155,w160],[w15,w102,w125,w155],[w102,w115,w125,w155],[w44,w64,w102,w155],[w44,w102,w155,w181],[w22,w64,w125,w155],[w22,w91,w125,w155],[w102,w125,w136,w155],[w47,w102,w125,w155],[w49,w102,w119,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_2 : LevelN true n40_T 3 n40_d3_2 :=
  levelStep_fast (nl := 37) (nx := n40_x2) (hintWords 64 10 [0x15523aab918216a,0x29018097100516]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3_3 : List (List Nat) := [[w91,w102,w125,w177],[w91,w125,w155,w177],[w91,w102,w119,w125],[w22,w102,w119,w125],[w22,w102,w125,w177],[w49,w102,w155,w181],[w95,w102,w125,w155],[w53,w102,w125,w155],[w102,w109,w125,w155],[w94,w102,w125,w155],[w22,w67,w102,w125],[w22,w67,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_3 : LevelN true n40_T 3 n40_d3_3 :=
  levelStep_fast (nl := 37) (nx := n40_x2) (hintWords 64 10 [0x1b100517f02ffe,0xfddf83adc47baa9,30]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3_4 : List (List Nat) := [[w22,w67,w125],[w22,w25,w102,w125],[w49,w116,w125,w155],[w102,w116,w125,w155],[w102,w130,w155],[w49,w89,w125,w155],[w89,w102,w125,w155],[w89,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_4 : LevelN true n40_T 3 n40_d3_4 :=
  levelStep_fast (nl := 37) (nx := n40_x2) (hintWords 128 9 [0x4106911a2425229f,0x488e60daa8c1891c,0x498708d98]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := ((n40_d3_0 ++ n40_d3_1) ++ (n40_d3_2 ++ (n40_d3_3 ++ n40_d3_4)))
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := (LevelN_append (LevelN_append n40_l3_0 n40_l3_1) (LevelN_append n40_l3_2 (LevelN_append n40_l3_3 n40_l3_4)))
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 56 = n40_d3.length := by decide +kernel
def n40_d4_0 : List (List Nat) := [[w86,w102,w125,w155],[w102,w125,w142,w155],[w44,w102,w125,w155],[w91,w102,w125,w155],[w102,w125,w155,w177],[w22,w102,w125,w155],[w49,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 56) (nx := n40_x3) (hintWords 128 9 [0xc162848874fc107,0xc8e387c67e1c6c4,0x11200a43a90406c4,0xe60b962a50992,0x1d201ea1b3464090,0x5a3364405415cf55,0x46be9ada04a91f5b,0x14c585f615095256,0x1bc8281a050155d3,0x2f5ca101f1e11465,0x3531b19b232c53b0,0x66528dda378a5bb6,0x3467]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 7 = n40_d4.length := by decide +kernel
def n40_d5_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 7) (nx := n40_x4) (hintWords 16 16 [0x6cbad5439210]) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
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

def n41_T : Nat := 0x8682868286828682
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n41_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xff00,6,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,6,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(3,[(0,0,1)]),(3,[(3,0,1)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,7,9,10,15],[0,2,3,4,5,6,8,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,0x80,0x200,0x400,0x8000]
def n41_QM : List Nat := [1,4,8,16,32,64,0x100,0x800,0x1000,0x2000,0x4000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 9 9 2047 5 11 2048 0x100200400801 0x7fffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x132333217615004,0x32133103303208]) n41_cfg (LevelN_nil true n41_T 5) rfl rfl (by decide +kernel)
def n41_d6 : List (List Nat) := n41_d6_0
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := n41_l6_0
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)

def n44_T : Nat := 0xa88aa88aa88aa88a
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n44_B n10_B n10_L (by decide +kernel)
def n44_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,0x80,0x800,0x2000,0x8000]
def n44_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x1000,0x4000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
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

def n45_T : Nat := 0x8086808680868086
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n45_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xcccc,4,[3,0,2],true) :=
  mkSlice (w := 2) n45_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n45_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff,6,[0,1,2],false) :=
  mkSlice (w := 0) n45_B n40_B n40_L (by decide +kernel)
def n45_Z : List SliceD := [(0xaaaa,4,[3,1,2],true),(0xcccc,4,[3,0,2],true),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[(0,0,1)]),(3,[(2,0,2)]),(3,[]),(3,[(2,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[1,2,7,15],[0,3,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,4,0x80,0x8000]
def n45_QM : List Nat := [1,8,16,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 7 7 4095 4 12 4096 0x1001001001 0xffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6_0 : LevelN true n45_T 6 n45_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x55519034d10828b,0x5a2d]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_d6 : List (List Nat) := n45_d6_0
theorem n45_l6 : LevelN true n45_T 6 n45_d6 := n45_l6_0
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)

def n47_T : Nat := 0x6a6a6a6a6a6a6a6a
def n47_R : List Nat := [0,1,2]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
def n47_Z : List SliceD := []
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by simp [n47_Z]
def n47_C : List (Nat × List (Nat × Nat × Nat)) := []
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,32,64]
def n47_QM : List Nat := [1,4,16,0x80]
def n47_C16 := toC16 n47_t.cuts
def n47_K16 := toC16 (n47_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 0 0 15 4 4 16 0x1111 0xffff n47_PM n47_QM n47_C16 n47_K16 := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_d1_0 : List (List Nat) := [[w102,w119]]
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
def n47_d2_0 : List (List Nat) := [[w102,w119,w125],[w102,w119],[w25,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l2_0 : LevelN true n47_T 2 n47_d2_0 :=
  levelStep_fast (nl := 1) (nx := n47_x1) (hintWords 2 64 [0]) n47_cfg n47_l1 n47_len1 rfl (by decide +kernel)
def n47_d2 : List (List Nat) := n47_d2_0
theorem n47_l2 : LevelN true n47_T 2 n47_d2 := n47_l2_0
def n47_x2 := toC16 n47_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len2 : 3 = n47_d2.length := by decide +kernel
def n47_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3_0 : LevelN true n47_T 3 n47_d3_0 :=
  levelStep_fast (nl := 3) (nx := n47_x2) (hintWords 8 21 [0x5458]) n47_cfg n47_l2 n47_len2 rfl (by decide +kernel)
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

def n48_T : Nat := 0x6a006a006a006a
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n48_B n10_B n10_L (by decide +kernel)
def n48_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n48_s0
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,64]
def n48_QM : List Nat := [1,4,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l4_0 : LevelN true n48_T 4 n48_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x118000011]) n48_cfg (LevelN_nil true n48_T 3) rfl rfl (by decide +kernel)
def n48_d4 : List (List Nat) := n48_d4_0
theorem n48_l4 : LevelN true n48_T 4 n48_d4 := n48_l4_0
def n48_x4 := toC16 n48_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len4 : 1 = n48_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 5 :=
  lowSearch n48_B n48_l4 (by decide +kernel)

def n49_T : Nat := 0x3eee3eee3eee3eee
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n49_B n19_B n19_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n49_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
def n49_K16 := toC16 (n49_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n49_PM n49_QM n49_C16 n49_K16 := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4_0 : LevelN true n49_T 4 n49_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_d4 : List (List Nat) := n49_d4_0
theorem n49_l4 : LevelN true n49_T 4 n49_d4 := n49_l4_0
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)

def n51_T : Nat := 0xbb8b8b80bb8b8b8
def n51_R : List Nat := [0,1,2,3,4]
def n51_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n51_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n51_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f0f0f,4,[0,3,4,1],false) :=
  mkSlice (w := 0) n51_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n51_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n51_B n35_B n35_L (by decide +kernel)
def n51_Z : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,4,[0,3,4,1],false),(0xff,3,[0,2,1],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[]),(4,[(1,1,3)]),(4,[(2,1,3)]),(4,[(1,2,3)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[3,4,5,7,11,12,13,15,19,20,21,23,24,25,27],[0,1,2,6,8,9,10,14,16,17,18,22,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [8,16,32,0x80,0x800,0x1000,0x2000,0x8000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def n51_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x4000,0x10000,0x20000,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 10 10 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d6_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x110013003200000,0x6318711661354310,0x616116661139313]) n51_cfg (LevelN_nil true n51_T 5) rfl rfl (by decide +kernel)
def n51_d6 : List (List Nat) := n51_d6_0
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := n51_l6_0
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 1 = n51_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 7 :=
  lowSearch n51_B n51_l6 (by decide +kernel)

def n53_T : Nat := 0x9998999899989998
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n37_B n37_L (by decide +kernel)
def n53_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000]
def n53_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_d4 : List (List Nat) := n53_d4_0
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := n53_l4_0
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)

def n54_T : Nat := 0x8782878287828782
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n54_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n54_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n54_B n47_B n47_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[(0,1,2)]),(2,[(0,0,1)]),(2,[(2,0,2),(0,0,1)]),(3,[]),(2,[]),(2,[(2,0,2)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,0x80,0x100,0x200,0x400,0x8000]
def n54_QM : List Nat := [1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w86,w155,w177,w189],[w22,w86,w155,w189],[w102,w121,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x112]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 3 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w86,w102,w155,w189],[w102,w125,w155,w177,w189],[w22,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 3) (nx := n54_x3) (hintWords 16 16 [0xa83232222983200,0x796565]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := n54_d4_0
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := n54_l4_0
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 3 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 3) (nx := n54_x4) (hintWords 16 16 [0x6555551a91000080,0x65155100001001]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := n54_d5_0
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := n54_l5_0
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 1 = n54_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 6 :=
  lowSearch n54_B n54_l5 (by decide +kernel)

def n55_T : Nat := 0x8786878687868786
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n55_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0xff,6,[0,1,2],false) :=
  mkSlice (w := 0) n55_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n55_B n47_B n47_L (by decide +kernel)
def n55_Z : List SliceD := [(0xf0f,4,[3,0,1],false),(0xff,6,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1)]),(2,[]),(1,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[(1,1,2)]),(1,[(2,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,2,7,8,9,10,15],[0,3,4,5,6,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,0x80,0x100,0x200,0x400,0x8000]
def n55_QM : List Nat := [1,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 11 11 511 7 9 512 0x40201008040201 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6_0 : LevelN true n55_T 6 n55_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x9066565608704321,0x6606506656560a]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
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

def n57_T : Nat := 0x8080ffaa8080ffaa
def n57_R : List Nat := [0,1,2,3,4]
def n57_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,19,23),(3,0,8),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n57_B n28_B n28_L (by decide +kernel)
def n57_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n57_s0
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,23,31],[0,2,4,6,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x800000,0x80000000]
def n57_QM : List Nat := [1,4,16,64,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 1 1 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d4_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n57_cfg (LevelN_nil true n57_T 3) rfl rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 1 = n57_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 5 :=
  lowSearch n57_B n57_l4 (by decide +kernel)

def n60_T : Nat := 0xee0ee000ee0ee
def n60_R : List Nat := [0,1,2,3,4]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0x55555555,4,[1,2,3,4],false) :=
  mkSlice (w := 0) n60_B n36_B n36_L (by decide +kernel)
def n60_Z : List SliceD := [(0x55555555,4,[1,2,3,4],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n60_s0
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[],[1,2,3,5,6,7,13,14,15,17,18,19],[0,4,8,9,10,11,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,4,8,32,64,0x80,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def n60_QM : List Nat := [1,16,0x100,0x200,0x400,0x800,0x1000,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 1 1 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d4_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n60_cfg (LevelN_nil true n60_T 3) rfl rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 1 = n60_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 5 :=
  lowSearch n60_B n60_l4 (by decide +kernel)

def n61_T : Nat := 0x38a038a038a038a
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n61_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n61_B n14_B n14_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,3,[0,3,1],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n61_s0
  · exact n61_s1
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [2,8,0x80,0x100,0x200]
def n61_QM : List Nat := [1,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w6,w125,w155,w189],[w102,w125,w181,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 2 = n61_d3.length := by decide +kernel
def n61_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 2) (nx := n61_x3) (hintWords 4 32 [0x78]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 1 = n61_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 5 :=
  lowSearch n61_B n61_l4 (by decide +kernel)

def n62_T : Nat := 0xead8ead8ead8ead8
def n62_R : List Nat := [0,1,2,3]
def n62_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_B : baseOK n62_T n62_R n62_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s0 : SliceProp true n62_R n62_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n62_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s1 : SliceProp true n62_R n62_T (0xf0f0,4,[0,3,1],true) :=
  mkSlice (w := 4) n62_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_s2 : SliceProp true n62_R n62_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n62_B n4_B n4_L (by decide +kernel)
def n62_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f0,4,[0,3,1],true),(0xff,3,[1,2,0],false)]
theorem n62_Z_ok : ∀ s ∈ n62_Z, SliceProp true n62_R n62_T s := by
  simp only [n62_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n62_s0
  · exact n62_s1
  · exact n62_s2
def n62_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(3,0,2)])]
def n62_t : Tabs := (n62_C.map (mkCut true n62_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_tp : TabsP true n62_R n62_T n62_t :=
  mkTabsP (cutsGood n62_Z_ok (by decide +kernel)) (by decide +kernel)
def n62_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n62_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000]
def n62_C16 := toC16 n62_t.cuts
def n62_K16 := toC16 (n62_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_cfg : DagCfg true n62_R n62_T n62_E n62_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n62_PM n62_QM n62_C16 n62_K16 := mkDagCfg n62_B n62_tp (by decide +kernel)
def n62_d3_0 : List (List Nat) := [[w57,w102,w155,w189],[w102,w125,w150,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l3_0 : LevelN true n62_T 3 n62_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n62_cfg (LevelN_nil true n62_T 2) rfl rfl (by decide +kernel)
def n62_d3 : List (List Nat) := n62_d3_0
theorem n62_l3 : LevelN true n62_T 3 n62_d3 := n62_l3_0
def n62_x3 := toC16 n62_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len3 : 2 = n62_d3.length := by decide +kernel
def n62_d4_0 : List (List Nat) := [[w67,w102,w125,w189],[w102,w125,w155,w189,w197],[w6,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l4_0 : LevelN true n62_T 4 n62_d4_0 :=
  levelStep_fast (nl := 2) (nx := n62_x3) (hintWords 8 21 [0xa226c0]) n62_cfg n62_l3 n62_len3 rfl (by decide +kernel)
def n62_d4 : List (List Nat) := n62_d4_0
theorem n62_l4 : LevelN true n62_T 4 n62_d4 := n62_l4_0
def n62_x4 := toC16 n62_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len4 : 3 = n62_d4.length := by decide +kernel
def n62_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_l5_0 : LevelN true n62_T 5 n62_d5_0 :=
  levelStep_fast (nl := 3) (nx := n62_x4) (hintWords 8 21 [0x244000ea60000492,0x4028a]) n62_cfg n62_l4 n62_len4 rfl (by decide +kernel)
def n62_d5 : List (List Nat) := n62_d5_0
theorem n62_l5 : LevelN true n62_T 5 n62_d5 := n62_l5_0
def n62_x5 := toC16 n62_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_len5 : 1 = n62_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n62_L : LowN true n62_R n62_T 6 :=
  lowSearch n62_B n62_l5 (by decide +kernel)

def n64_T : Nat := 0xeabfc88ceabfc88c
def n64_R : List Nat := [0,1,2,3,4]
def n64_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_B : baseOK n64_T n64_R n64_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s0 : SliceProp true n64_R n64_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n64_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s1 : SliceProp true n64_R n64_T (0xf0f0f0f0,6,[1,0,4,3],false) :=
  mkSlice (w := 4) n64_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s2 : SliceProp true n64_R n64_T (0xff00ff,4,[0,4,1,2],false) :=
  mkSlice (w := 0) n64_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s3 : SliceProp true n64_R n64_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n64_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s4 : SliceProp true n64_R n64_T (0xffff,5,[1,0,2,3],false) :=
  mkSlice (w := 0) n64_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_s5 : SliceProp true n64_R n64_T (0xffff0000,5,[3,1,2,0],true) :=
  mkSlice (w := 16) n64_B n48_B n48_L (by decide +kernel)
def n64_Z : List SliceD := [(0xcccc,4,[2,3,0],true),(0xf0f0f0f0,6,[1,0,4,3],false),(0xff00ff,4,[0,4,1,2],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,5,[1,0,2,3],false),(0xffff0000,5,[3,1,2,0],true)]
theorem n64_Z_ok : ∀ s ∈ n64_Z, SliceProp true n64_R n64_T s := by
  simp only [n64_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n64_s0
  · exact n64_s1
  · exact n64_s2
  · exact n64_s3
  · exact n64_s4
  · exact n64_s5
def n64_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(0,[]),(1,[]),(1,[(1,1,3)]),(1,[(3,1,3)]),(5,[])]
def n64_t : Tabs := (n64_C.map (mkCut true n64_Z),[],[],[2,3,7,11,14,15,16,17,18,19,20,21,23,25,27,29,30,31],[0,1,4,5,6,8,9,10,12,13,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_tp : TabsP true n64_R n64_T n64_t :=
  mkTabsP (cutsGood n64_Z_ok (by decide +kernel)) (by decide +kernel)
def n64_PM : List Nat := [4,8,0x80,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n64_QM : List Nat := [1,2,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x400000,0x1000000,0x4000000,0x10000000]
def n64_C16 := toC16 n64_t.cuts
def n64_K16 := toC16 (n64_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_cfg : DagCfg true n64_R n64_T n64_E n64_t 8 8 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n64_PM n64_QM n64_C16 n64_K16 := mkDagCfg n64_B n64_tp (by decide +kernel)
def n64_d6_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_l6_0 : LevelN true n64_T 6 n64_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x3492c450649246db,0x2440292e9100b6db,0x1052]) n64_cfg (LevelN_nil true n64_T 5) rfl rfl (by decide +kernel)
def n64_d6 : List (List Nat) := n64_d6_0
theorem n64_l6 : LevelN true n64_T 6 n64_d6 := n64_l6_0
def n64_x6 := toC16 n64_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_len6 : 1 = n64_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64_L : LowN true n64_R n64_T 7 :=
  lowSearch n64_B n64_l6 (by decide +kernel)

def n67_T : Nat := 0x2c002c002c002c0
def n67_R : List Nat := [0,1,2,3]
def n67_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n67_B n6_B n6_L (by decide +kernel)
def n67_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [64,0x80,0x200]
def n67_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l5_0 : LevelN true n67_T 5 n67_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n67_cfg (LevelN_nil true n67_T 4) rfl rfl (by decide +kernel)
def n67_d5 : List (List Nat) := n67_d5_0
theorem n67_l5 : LevelN true n67_T 5 n67_d5 := n67_l5_0
def n67_x5 := toC16 n67_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len5 : 1 = n67_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 6 :=
  lowSearch n67_B n67_l5 (by decide +kernel)

def n68_T : Nat := 0x2ca02ca02ca02ca
def n68_R : List Nat := [0,1,2,3]
def n68_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_B : baseOK n68_T n68_R n68_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s0 : SliceProp true n68_R n68_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n68_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_s1 : SliceProp true n68_R n68_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n68_B n4_B n4_L (by decide +kernel)
def n68_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n68_Z_ok : ∀ s ∈ n68_Z, SliceProp true n68_R n68_T s := by
  simp only [n68_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n68_s0
  · exact n68_s1
def n68_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n68_t : Tabs := (n68_C.map (mkCut true n68_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_tp : TabsP true n68_R n68_T n68_t :=
  mkTabsP (cutsGood n68_Z_ok (by decide +kernel)) (by decide +kernel)
def n68_PM : List Nat := [2,8,64,0x80,0x200]
def n68_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n68_C16 := toC16 n68_t.cuts
def n68_K16 := toC16 (n68_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_cfg : DagCfg true n68_R n68_T n68_E n68_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n68_PM n68_QM n68_C16 n68_K16 := mkDagCfg n68_B n68_tp (by decide +kernel)
def n68_d3_0 : List (List Nat) := [[w22,w125,w155,w189],[w7,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l3_0 : LevelN true n68_T 3 n68_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n68_cfg (LevelN_nil true n68_T 2) rfl rfl (by decide +kernel)
def n68_d3 : List (List Nat) := n68_d3_0
theorem n68_l3 : LevelN true n68_T 3 n68_d3 := n68_l3_0
def n68_x3 := toC16 n68_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len3 : 2 = n68_d3.length := by decide +kernel
def n68_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_l4_0 : LevelN true n68_T 4 n68_d4_0 :=
  levelStep_fast (nl := 2) (nx := n68_x3) (hintWords 4 32 [0xd8]) n68_cfg n68_l3 n68_len3 rfl (by decide +kernel)
def n68_d4 : List (List Nat) := n68_d4_0
theorem n68_l4 : LevelN true n68_T 4 n68_d4 := n68_l4_0
def n68_x4 := toC16 n68_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_len4 : 1 = n68_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68_L : LowN true n68_R n68_T 5 :=
  lowSearch n68_B n68_l4 (by decide +kernel)

def n69_T : Nat := 0x8e8e8e8e8e8e8e8e
def n69_R : List Nat := [0,1,2]
def n69_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_B : baseOK n69_T n69_R n69_E = true := by decide +kernel
def n69_Z : List SliceD := []
theorem n69_Z_ok : ∀ s ∈ n69_Z, SliceProp true n69_R n69_T s := by simp [n69_Z]
def n69_C : List (Nat × List (Nat × Nat × Nat)) := []
def n69_t : Tabs := (n69_C.map (mkCut true n69_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_tp : TabsP true n69_R n69_T n69_t :=
  mkTabsP (cutsGood n69_Z_ok (by decide +kernel)) (by decide +kernel)
def n69_PM : List Nat := [2,4,8,0x80]
def n69_QM : List Nat := [1,16,32,64]
def n69_C16 := toC16 n69_t.cuts
def n69_K16 := toC16 (n69_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_cfg : DagCfg true n69_R n69_T n69_E n69_t 0 0 15 4 4 16 0x1111 0xffff n69_PM n69_QM n69_C16 n69_K16 := mkDagCfg n69_B n69_tp (by decide +kernel)
def n69_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_l3_0 : LevelN true n69_T 3 n69_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n69_cfg (LevelN_nil true n69_T 2) rfl rfl (by decide +kernel)
def n69_d3 : List (List Nat) := n69_d3_0
theorem n69_l3 : LevelN true n69_T 3 n69_d3 := n69_l3_0
def n69_x3 := toC16 n69_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_len3 : 1 = n69_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n69_L : LowN true n69_R n69_T 4 :=
  lowSearch n69_B n69_l3 (by decide +kernel)

def n70_T : Nat := 0xe8e8e8e8e8e8e8e8
def n70_R : List Nat := [0,1,2]
def n70_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_B : baseOK n70_T n70_R n70_E = true := by decide +kernel
def n70_Z : List SliceD := []
theorem n70_Z_ok : ∀ s ∈ n70_Z, SliceProp true n70_R n70_T s := by simp [n70_Z]
def n70_C : List (Nat × List (Nat × Nat × Nat)) := []
def n70_t : Tabs := (n70_C.map (mkCut true n70_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_tp : TabsP true n70_R n70_T n70_t :=
  mkTabsP (cutsGood n70_Z_ok (by decide +kernel)) (by decide +kernel)
def n70_PM : List Nat := [8,32,64,0x80]
def n70_QM : List Nat := [1,2,4,16]
def n70_C16 := toC16 n70_t.cuts
def n70_K16 := toC16 (n70_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n70_cfg : DagCfg true n70_R n70_T n70_E n70_t 0 0 15 4 4 16 0x1111 0xffff n70_PM n70_QM n70_C16 n70_K16 := mkDagCfg n70_B n70_tp (by decide +kernel)
def n70_d3_0 : List (List Nat) := [[w102,w125,w155]]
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

def n71_T : Nat := 0x89e889e889e889e8
def n71_R : List Nat := [0,1,2,3]
def n71_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_B : baseOK n71_T n71_R n71_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s0 : SliceProp true n71_R n71_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n71_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s1 : SliceProp true n71_R n71_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n71_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s2 : SliceProp true n71_R n71_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n71_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s3 : SliceProp true n71_R n71_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n71_B n69_B n69_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s4 : SliceProp true n71_R n71_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n71_B n70_B n70_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_s5 : SliceProp true n71_R n71_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n71_B n19_B n19_L (by decide +kernel)
def n71_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n71_Z_ok : ∀ s ∈ n71_Z, SliceProp true n71_R n71_T s := by
  simp only [n71_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n71_s0
  · exact n71_s1
  · exact n71_s2
  · exact n71_s3
  · exact n71_s4
  · exact n71_s5
def n71_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(4,[]),(2,[]),(5,[]),(1,[]),(0,[(0,0,1)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,0,1)]),(1,[(3,0,1)]),(0,[(3,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(2,0,1)]),(1,[(1,0,1)]),(0,[(3,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(2,1,3)]),(0,[(1,0,2)]),(1,[(3,0,2)]),(0,[(3,0,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2),(3,1,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(3,0,2)]),(1,[(1,0,2)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(2,1,2)]),(0,[(2,1,2),(3,1,2)]),(0,[(3,1,2)]),(5,[(1,0,1)]),(5,[(2,0,2)]),(2,[(1,1,2)]),(2,[(1,0,2)]),(2,[(1,0,2),(3,1,3)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(1,[(2,1,2)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(1,1,2)]),(1,[(2,1,2),(3,1,2)]),(1,[(3,1,2)])]
def n71_t : Tabs := (n71_C.map (mkCut true n71_Z),[],[[],[0]],[3,5,6,7,8,11,15],[0,1,2,4,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_tp : TabsP true n71_R n71_T n71_t :=
  mkTabsP (cutsGood n71_Z_ok (by decide +kernel)) (by decide +kernel)
def n71_PM : List Nat := [8,32,64,0x80,0x100,0x800,0x8000]
def n71_QM : List Nat := [1,2,4,16,0x200,0x400,0x1000,0x2000,0x4000]
def n71_C16 := toC16 n71_t.cuts
def n71_K16 := toC16 (n71_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_cfg : DagCfg true n71_R n71_T n71_E n71_t 50 50 511 7 9 512 0x40201008040201 0x7fffffffffffffff n71_PM n71_QM n71_C16 n71_K16 := mkDagCfg n71_B n71_tp (by decide +kernel)
def n71_d2_0 : List (List Nat) := [[w102,w125,w145],[w9,w53,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l2_0 : LevelN true n71_T 2 n71_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n71_cfg (LevelN_nil true n71_T 1) rfl rfl (by decide +kernel)
def n71_d2 : List (List Nat) := n71_d2_0
theorem n71_l2 : LevelN true n71_T 2 n71_d2 := n71_l2_0
def n71_x2 := toC16 n71_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len2 : 2 = n71_d2.length := by decide +kernel
def n71_d3_0 : List (List Nat) := [[w42,w102,w125,w189],[w37,w102,w125,w192],[w27,w102,w125,w144],[w38,w102,w125,w200],[w41,w102,w125,w155],[w33,w102,w125,w138],[w30,w102,w125,w139],[w9,w102,w125,w146],[w53,w117,w155,w189],[w9,w53,w54,w102],[w9,w102,w132,w181],[w9,w46,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l3_0 : LevelN true n71_T 3 n71_d3_0 :=
  levelStep_fast (nl := 2) (nx := n71_x2) (hintWords 64 10 [0x35cf3cb2cb2cb2]) n71_cfg n71_l2 n71_len2 rfl (by decide +kernel)
def n71_d3 : List (List Nat) := n71_d3_0
theorem n71_l3 : LevelN true n71_T 3 n71_d3 := n71_l3_0
def n71_x3 := toC16 n71_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len3 : 12 = n71_d3.length := by decide +kernel
def n71_d4_0 : List (List Nat) := [[w102,w125,w134,w184,w189],[w102,w125,w142,w155,w192],[w102,w125,w142,w155,w159],[w27,w37,w102,w125,w189],[w102,w125,w142,w155,w193],[w102,w125,w142,w144,w155],[w102,w125,w142,w183,w189],[w38,w102,w125,w142,w189],[w102,w125,w138,w155,w200],[w102,w125,w142,w151,w189],[w33,w102,w125,w142,w189],[w8,w39,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_0 : LevelN true n71_T 4 n71_d4_0 :=
  levelStep_fast (nl := 12) (nx := n71_x3) (hintWords 64 10 [0x3f4cf233304bc87,0xdf6d42d534b40d0,0x6b6137617]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_1 : List (List Nat) := [[w102,w125,w155,w182,w189],[w28,w102,w125,w155,w189],[w102,w125,w141,w155,w189],[w40,w102,w125,w155,w189],[w102,w126,w142,w155,w189],[w102,w125,w143,w155,w189],[w102,w125,w139,w155,w189],[w9,w30,w102,w125,w142],[w102,w125,w146,w155,w189],[w102,w125,w135,w155,w189],[w53,w54,w102,w155,w189],[w9,w53,w102,w125,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_1 : LevelN true n71_T 4 n71_d4_1 :=
  levelStep_fast (nl := 12) (nx := n71_x3) (hintWords 64 10 [0xc08430a07820dd,0x818c2e780f8042,0xec2efa079]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_2 : List (List Nat) := [[w102,w125,w155,w173,w189],[w102,w132,w155,w181,w189],[w96,w102,w125,w155,w189],[w9,w54,w102,w125,w177],[w102,w107,w125,w181,w189],[w102,w130,w155,w189,w199],[w102,w116,w125,w189,w204],[w102,w111,w125,w155,w189],[w49,w57,w102,w155,w189],[w83,w102,w125,w155,w189],[w49,w75,w102,w125,w189],[w57,w102,w125,w147,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_2 : LevelN true n71_T 4 n71_d4_2 :=
  levelStep_fast (nl := 12) (nx := n71_x3) (hintWords 128 9 [0x20aec148780a301,0x94814e9c1a7]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4_3 : List (List Nat) := [[w102,w125,w155,w172,w199],[w9,w102,w117,w125,w155],[w54,w102,w107,w125,w155],[w52,w102,w125,w155,w189],[w102,w118,w125,w155,w189],[w45,w102,w125,w155,w189],[w9,w102,w113,w125],[w46,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l4_3 : LevelN true n71_T 4 n71_d4_3 :=
  levelStep_fast (nl := 12) (nx := n71_x3) (hintWords 128 9 [0x2850a140104140c8,0x3d7ae4102]) n71_cfg n71_l3 n71_len3 rfl (by decide +kernel)
def n71_d4 : List (List Nat) := ((n71_d4_0 ++ n71_d4_1) ++ (n71_d4_2 ++ n71_d4_3))
theorem n71_l4 : LevelN true n71_T 4 n71_d4 := (LevelN_append (LevelN_append n71_l4_0 n71_l4_1) (LevelN_append n71_l4_2 n71_l4_3))
def n71_x4 := toC16 n71_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len4 : 44 = n71_d4.length := by decide +kernel
def n71_d5_0 : List (List Nat) := [[w102,w125,w134,w142,w155,w189],[w102,w125,w142,w155,w184,w189],[w27,w102,w125,w142,w155,w189],[w37,w102,w125,w142,w155,w189],[w102,w125,w138,w142,w155,w189],[w102,w125,w142,w155,w189,w200],[w8,w102,w125,w142,w155,w189],[w39,w102,w125,w142,w155,w189],[w102,w125,w142,w147,w155,w189],[w102,w125,w142,w155,w189,w204],[w9,w102,w125,w142,w155,w189],[w30,w102,w125,w142,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_0 : LevelN true n71_T 5 n71_d5_0 :=
  levelStep_fast (nl := 44) (nx := n71_x4) (hintWords 128 9 [0x1642848806c8086,0x81cd408d68cc183,0x380845a8314ddb01,0x208e8b152809d39,0x4286de843209e3b,0x304fdf0238f4116,0x4008081813e08201,0x430616100dd04081,0x28a08203028a203,0x450808083491c146]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_1 : List (List Nat) := [[w49,w102,w125,w177,w189],[w53,w102,w125,w155,w189],[w102,w125,w155,w177,w189,w199],[w54,w102,w125,w155,w177,w189],[w9,w102,w125,w177,w189],[w102,w116,w125,w155,w189],[w49,w102,w125,w155,w189,w197],[w49,w73,w102,w125,w155,w189],[w49,w102,w125,w189,w204],[w54,w102,w125,w155,w197],[w57,w102,w125,w155,w189],[w102,w125,w147,w155,w197]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_1 : LevelN true n71_T 5 n71_d5_1 :=
  levelStep_fast (nl := 44) (nx := n71_x4) (hintWords 256 8 [0x325010301010003,0x300260101050103,0x101010101010003,0x1010a0a02040402,0x20301254901480e,0x100770104014a04,0x4d48057802010203,0x103037a00030402,0x4901222501030101,0x302020101024d25,0xa7b03030a0e03,0x203010103000101,0x2007b0350020404,0x2852057d03040328,0x2a0202037f020301,0x2010103502a0301,0x301055401010302,0x228020402000201,0x2b2b0405020204,0x101030404000202,0x1b16160204040203,0x200020455040452,0x228025504028202,0x10104]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5_2 : List (List Nat) := [[w102,w117,w125,w155,w189],[w9,w54,w102,w125,w155],[w102,w125,w155,w172,w189],[w58,w102,w125,w155,w189],[w102,w107,w125,w155,w189],[w9,w30,w102,w125],[w102,w113,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l5_2 : LevelN true n71_T 5 n71_d5_2 :=
  levelStep_fast (nl := 44) (nx := n71_x4) (hintWords 256 8 [0x2021677161b0202,0x301010300040400,0x22b570202020202,0x2570202052b2b58,0x4d02020201022702,0x203032e1c2b2c2b,0x5659053e05020202,0x202020103010302,0x100415a00020202,0x303020102020101,0x401018001212102,0x3226e0303010104,0x2055b4305040403,0x4e02010102020101,0x303020302580403,0x202030303030303,0x28802020202025c,0x202302345230202,0x55d460502020101,0x202020201010101,0x5c02010202]) n71_cfg n71_l4 n71_len4 rfl (by decide +kernel)
def n71_d5 : List (List Nat) := (n71_d5_0 ++ (n71_d5_1 ++ n71_d5_2))
theorem n71_l5 : LevelN true n71_T 5 n71_d5 := (LevelN_append n71_l5_0 (LevelN_append n71_l5_1 n71_l5_2))
def n71_x5 := toC16 n71_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len5 : 31 = n71_d5.length := by decide +kernel
def n71_d6_0 : List (List Nat) := [[w102,w125,w142,w155,w189],[w102,w125,w155,w177,w189],[w49,w102,w125,w155,w189],[w102,w125,w155,w189,w197],[w54,w102,w125,w155,w189],[w102,w125,w147,w155,w189],[w102,w125,w155,w189,w204],[w9,w102,w125,w155,w189],[w30,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l6_0 : LevelN true n71_T 6 n71_d6_0 :=
  levelStep_fast (nl := 31) (nx := n71_x5) (hintWords 128 9 [0xa000000000000,0x280,0x50a142850000000,0x168059836414285,0x3908e023704d81b5,0x3d78edd02,0x302040810204001,0x102040800000001,0x102040810a05f01,0x102040c11d0073f,0x102080818404081,0x3860c1830404201,0x3060c0810200183,0xa040c183080c103,0x30605f010614505,0x102041838a2a20a,0x46020c2850a14085,0x4183,0x204102020008000,0x40510ddf3608102,0x408102848e08204,0x208102490520204,0x402101840210184,0x2040a5020408204,0x202081020808100,0x160a58102040c102,0x28e081642d04b05,0x204082850a14102,0x4b04081020414102,0x4c040812d38e8e02,0x206040830408002,0x6b0408102040a482,0x206040830408282,0x20608102040b402,0x204081020208102,0x102040815e7dd9f,0x102000820810165,0x10204081d804081,0x102140820810146,0x102080829a04081,0x3020c0820408102,0x306001830738183,0x20408283060f683,0x106b113c4404081,0x20810202060c0c2,0x4040c181c2041ea,0x202041029608204,0x20540102053c101,0x2040b7820408002,0x3d48081020208105,0x2040808102058a4,0x204081010204082,0x9e080820408102]) n71_cfg n71_l5 n71_len5 rfl (by decide +kernel)
def n71_d6 : List (List Nat) := n71_d6_0
theorem n71_l6 : LevelN true n71_T 6 n71_d6 := n71_l6_0
def n71_x6 := toC16 n71_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len6 : 9 = n71_d6.length := by decide +kernel
def n71_d7_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_l7_0 : LevelN true n71_T 7 n71_d7_0 :=
  levelStep_fast (nl := 9) (nx := n71_x6) (hintWords 64 10 [0xd40f40cc0140c80,0xd85f85d05f05fc0,0xeb9e37]) n71_cfg n71_l6 n71_len6 rfl (by decide +kernel)
def n71_d7 : List (List Nat) := n71_d7_0
theorem n71_l7 : LevelN true n71_T 7 n71_d7 := n71_l7_0
def n71_x7 := toC16 n71_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_len7 : 1 = n71_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n71_L : LowN true n71_R n71_T 8 :=
  lowSearch n71_B n71_l7 (by decide +kernel)

def n72_T : Nat := 0x80ee80ee80ee80ee
def n72_R : List Nat := [0,1,2,3]
def n72_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_B : baseOK n72_T n72_R n72_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_s0 : SliceProp true n72_R n72_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n72_B n69_B n69_L (by decide +kernel)
def n72_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n72_Z_ok : ∀ s ∈ n72_Z, SliceProp true n72_R n72_T s := by
  simp only [n72_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n72_s0
def n72_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n72_t : Tabs := (n72_C.map (mkCut true n72_Z),[],[],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_tp : TabsP true n72_R n72_T n72_t :=
  mkTabsP (cutsGood n72_Z_ok (by decide +kernel)) (by decide +kernel)
def n72_PM : List Nat := [2,4,8,32,64,0x80,0x8000]
def n72_QM : List Nat := [1,16,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def n72_C16 := toC16 n72_t.cuts
def n72_K16 := toC16 (n72_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_cfg : DagCfg true n72_R n72_T n72_E n72_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff n72_PM n72_QM n72_C16 n72_K16 := mkDagCfg n72_B n72_tp (by decide +kernel)
def n72_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_l4_0 : LevelN true n72_T 4 n72_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n72_cfg (LevelN_nil true n72_T 3) rfl rfl (by decide +kernel)
def n72_d4 : List (List Nat) := n72_d4_0
theorem n72_l4 : LevelN true n72_T 4 n72_d4 := n72_l4_0
def n72_x4 := toC16 n72_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_len4 : 1 = n72_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n72_L : LowN true n72_R n72_T 5 :=
  lowSearch n72_B n72_l4 (by decide +kernel)

def n73_T : Nat := 0xe8ace8ace8ace8ac
def n73_R : List Nat := [0,1,2,3]
def n73_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_B : baseOK n73_T n73_R n73_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s0 : SliceProp true n73_R n73_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n73_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s1 : SliceProp true n73_R n73_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n73_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s2 : SliceProp true n73_R n73_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n73_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_s3 : SliceProp true n73_R n73_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n73_B n70_B n70_L (by decide +kernel)
def n73_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[2,3,0],true),(0xff,3,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n73_Z_ok : ∀ s ∈ n73_Z, SliceProp true n73_R n73_T s := by
  simp only [n73_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n73_s0
  · exact n73_s1
  · exact n73_s2
  · exact n73_s3
def n73_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(1,[(1,1,2)]),(0,[(2,0,2)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(1,[(2,1,2),(2,0,2)]),(0,[(2,0,1),(0,0,2)]),(1,[(2,0,2)]),(0,[(2,0,1)]),(1,[(1,0,2)]),(1,[(1,1,2),(1,0,2)]),(1,[(2,0,2),(2,1,2)]),(0,[(2,0,2),(0,0,1)]),(0,[(0,0,1)])]
def n73_t : Tabs := (n73_C.map (mkCut true n73_Z),[],[[]],[2,3,5,7,11,13,14,15],[0,1,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_tp : TabsP true n73_R n73_T n73_t :=
  mkTabsP (cutsGood n73_Z_ok (by decide +kernel)) (by decide +kernel)
def n73_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x4000,0x8000]
def n73_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000]
def n73_C16 := toC16 n73_t.cuts
def n73_K16 := toC16 (n73_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_cfg : DagCfg true n73_R n73_T n73_E n73_t 17 17 255 8 8 256 0x101010101010101 0xffffffffffffffff n73_PM n73_QM n73_C16 n73_K16 := mkDagCfg n73_B n73_tp (by decide +kernel)
def n73_d3_0 : List (List Nat) := [[w63,w67,w125,w155],[w25,w63,w102,w155],[w7,w102,w121,w155],[w125,w140,w155,w177],[w90,w102,w122,w155],[w67,w88,w125,w155],[w67,w73,w125,w166],[w67,w73,w93,w125],[w67,w106,w125,w155],[w125,w136,w155,w197],[w25,w102,w123,w155],[w65,w102,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_0 : LevelN true n73_T 3 n73_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xeed98]) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3_1 : List (List Nat) := [[w88,w102,w119,w155],[w65,w73,w102,w155],[w73,w109,w125,w155],[w25,w102,w140,w155],[w25,w102,w122,w180],[w25,w51,w102,w122],[w70,w125,w155,w189],[w70,w122,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l3_1 : LevelN true n73_T 3 n73_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x99f]) n73_cfg (LevelN_nil true n73_T 2) rfl rfl (by decide +kernel)
def n73_d3 : List (List Nat) := (n73_d3_0 ++ n73_d3_1)
theorem n73_l3 : LevelN true n73_T 3 n73_d3 := (LevelN_append n73_l3_0 n73_l3_1)
def n73_x3 := toC16 n73_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len3 : 20 = n73_d3.length := by decide +kernel
def n73_d4_0 : List (List Nat) := [[w62,w102,w125,w155,w189],[w102,w125,w155,w162,w189],[w16,w102,w125,w155,w189],[w102,w115,w125,w155,w189],[w63,w64,w102,w125,w155],[w63,w102,w125,w155],[w5,w64,w102,w125,w155],[w64,w67,w125,w155,w189],[w25,w64,w102,w155,w189],[w67,w125,w155,w177,w189],[w102,w121,w125,w155,w189],[w102,w122,w125,w155,w177]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_0 : LevelN true n73_T 4 n73_d4_0 :=
  levelStep_fast (nl := 20) (nx := n73_x3) (hintWords 32 12 [0x90252002018022,0x1aa2239832344e6,0x329360572]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_1 : List (List Nat) := [[w7,w102,w125,w155,w177],[w90,w102,w125,w155,w189],[w67,w73,w125,w155,w189],[w67,w73,w125,w155],[w67,w102,w122,w125,w155],[w7,w67,w102,w125,w155],[w102,w119,w125,w155,w197],[w25,w102,w125,w155,w197],[w102,w123,w125,w155],[w88,w102,w125,w155,w189],[w102,w125,w155,w166,w189],[w93,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_1 : LevelN true n73_T 4 n73_d4_1 :=
  levelStep_fast (nl := 20) (nx := n73_x3) (hintWords 32 12 [0xb446300000aa853,0xd8f59546a273b17,0x420d900039024,0x21e0821]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_2 : List (List Nat) := [[w73,w88,w102,w125,w155],[w88,w102,w125,w155],[w73,w102,w125,w155,w166],[w73,w93,w102,w125,w155],[w73,w102,w119,w125,w155],[w25,w73,w102,w125,w155],[w102,w125,w136,w155,w189],[w25,w102,w119,w155,w189],[w102,w109,w125,w155,w189],[w25,w102,w122,w155,w189],[w25,w102,w122,w155],[w102,w125,w140,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_2 : LevelN true n73_T 4 n73_d4_2 :=
  levelStep_fast (nl := 20) (nx := n73_x3) (hintWords 64 10 [0x756145181040001,0x7860030400d7046,0x4268b4837d0758,0x4a008200000009f,0x418a1249]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4_3 : List (List Nat) := [[w102,w125,w155,w180,w189],[w51,w102,w125,w155,w189],[w102,w122,w125,w140,w155],[w102,w125,w140,w155],[w102,w122,w125,w155,w180],[w51,w102,w122,w125,w155],[w102,w106,w125,w155],[w102,w125,w155,w172,w189],[w26,w102,w125,w155,w189],[w102,w113,w125,w155,w189],[w102,w120,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l4_3 : LevelN true n73_T 4 n73_d4_3 :=
  levelStep_fast (nl := 20) (nx := n73_x3) (hintWords 64 10 [0x1040410400418c3,0x9078040001d4041,0x881002002841,0x40001046645186,0x40001]) n73_cfg n73_l3 n73_len3 rfl (by decide +kernel)
def n73_d4 : List (List Nat) := ((n73_d4_0 ++ n73_d4_1) ++ (n73_d4_2 ++ n73_d4_3))
theorem n73_l4 : LevelN true n73_T 4 n73_d4 := (LevelN_append (LevelN_append n73_l4_0 n73_l4_1) (LevelN_append n73_l4_2 n73_l4_3))
def n73_x4 := toC16 n73_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len4 : 47 = n73_d4.length := by decide +kernel
def n73_d5_0 : List (List Nat) := [[w64,w102,w125,w155,w189],[w102,w125,w155,w177,w189],[w67,w102,w125,w155,w189],[w102,w125,w155,w197],[w73,w102,w125,w155,w189],[w73,w102,w125,w155],[w102,w119,w125,w155,w189],[w25,w102,w125,w155,w189],[w102,w122,w125,w155,w189],[w102,w122,w125,w155],[w7,w102,w125,w155],[w102,w125,w147,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_0 : LevelN true n73_T 5 n73_d5_0 :=
  levelStep_fast (nl := 47) (nx := n73_x4) (hintWords 64 10 [0x55513491083082,0x82083040017016,0xc30826420c3603,0x9b30c0c3683683,0x400010c375c093,0x10c37820910da,0xc30c3683603040,0x1040e284a2a07c3,0x1230030030c30c3,0x940124,0x9c1981081001000,0x10017c3041a01,0x40001040001040,0x6aa41196040000,0xc30c31860ec06b,0xef0c6b86b600c3,0x42082c2d8d0411,0xc2082c02081000,0x42082c034f1,0x82c2e90b2d9081,0x43d01082cf2082,0xd81d41001040001,0x40040040c82041,0x5811f8dc1040001,0x847707082082,0xcc20820ba079040,0x80000000ec0002,0x745082082000000,0x43f01082082885,0x100107d081040,0x41040041]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5_1 : List (List Nat) := [[w30,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l5_1 : LevelN true n73_T 5 n73_d5_1 :=
  levelStep_fast (nl := 47) (nx := n73_x4) (hintWords 64 10 [0x1fc10810c1f81,0x40041001040041]) n73_cfg n73_l4 n73_len4 rfl (by decide +kernel)
def n73_d5 : List (List Nat) := (n73_d5_0 ++ n73_d5_1)
theorem n73_l5 : LevelN true n73_T 5 n73_d5 := (LevelN_append n73_l5_0 n73_l5_1)
def n73_x5 := toC16 n73_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len5 : 13 = n73_d5.length := by decide +kernel
def n73_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_l6_0 : LevelN true n73_T 6 n73_d6_0 :=
  levelStep_fast (nl := 13) (nx := n73_x5) (hintWords 32 12 [0x500398e4388843,0x16c00d645815ed5,0xe801c]) n73_cfg n73_l5 n73_len5 rfl (by decide +kernel)
def n73_d6 : List (List Nat) := n73_d6_0
theorem n73_l6 : LevelN true n73_T 6 n73_d6 := n73_l6_0
def n73_x6 := toC16 n73_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_len6 : 1 = n73_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n73_L : LowN true n73_R n73_T 7 :=
  lowSearch n73_B n73_l6 (by decide +kernel)

def n74_T : Nat := 0x8086fa828086fa82
def n74_R : List Nat := [0,1,2,3,4]
def n74_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_B : baseOK n74_T n74_R n74_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s0 : SliceProp true n74_R n74_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n74_B n67_B n67_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s1 : SliceProp true n74_R n74_T (0xaaaaaaaa,6,[4,3,1,2],true) :=
  mkSlice (w := 1) n74_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s2 : SliceProp true n74_R n74_T (0x33333333,5,[0,3,2,4],false) :=
  mkSlice (w := 0) n74_B n68_B n68_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s3 : SliceProp true n74_R n74_T (0xcccccccc,8,[0,2,3,4],false) :=
  mkSlice (w := 2) n74_B n71_B n71_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s4 : SliceProp true n74_R n74_T (0xf0f0f0f,7,[0,1,3,4],false) :=
  mkSlice (w := 0) n74_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s5 : SliceProp true n74_R n74_T (0xff00ff,7,[0,1,2,4],false) :=
  mkSlice (w := 0) n74_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s6 : SliceProp true n74_R n74_T (0xff00ff00,5,[0,2,1,4],false) :=
  mkSlice (w := 8) n74_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s7 : SliceProp true n74_R n74_T (0xffff,7,[3,0,2,1],false) :=
  mkSlice (w := 0) n74_B n73_B n73_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_s8 : SliceProp true n74_R n74_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n74_B n45_B n45_L (by decide +kernel)
def n74_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[4,3,1,2],true),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,8,[0,2,3,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xff00ff,7,[0,1,2,4],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff,7,[3,0,2,1],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n74_Z_ok : ∀ s ∈ n74_Z, SliceProp true n74_R n74_T s := by
  simp only [n74_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n74_s0
  · exact n74_s1
  · exact n74_s2
  · exact n74_s3
  · exact n74_s4
  · exact n74_s5
  · exact n74_s6
  · exact n74_s7
  · exact n74_s8
def n74_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[(0,0,2)]),(8,[(1,0,2)]),(8,[(2,0,2)]),(8,[(3,0,2)]),(6,[]),(8,[]),(8,[(0,0,3)]),(8,[(3,0,3)]),(8,[(0,2,3)]),(8,[(3,2,3)]),(0,[]),(1,[]),(4,[]),(5,[]),(3,[]),(3,[(1,0,1)]),(5,[(1,0,2)]),(2,[]),(7,[]),(8,[(1,0,2),(3,3,4)]),(4,[(2,0,2)]),(3,[(1,0,1),(3,2,4)]),(7,[(1,1,2)]),(3,[(2,0,1)]),(1,[(3,1,3)]),(8,[(2,0,2),(1,3,4)]),(4,[(1,0,2)]),(3,[(2,0,1),(1,2,4)]),(5,[(2,0,2)]),(7,[(2,1,2)]),(8,[(1,0,3)]),(3,[(1,0,2)]),(3,[(1,0,2),(3,1,4)]),(7,[(1,0,1),(3,2,4)]),(8,[(1,0,3),(3,2,4)]),(7,[(1,0,1)]),(3,[(2,0,2)]),(1,[(2,1,3)]),(8,[(2,0,3),(1,2,4)]),(3,[(2,0,2),(1,1,4)]),(7,[(3,0,1),(1,2,4)]),(8,[(2,0,3)]),(7,[(3,0,1)]),(3,[(1,1,2)]),(0,[(1,1,2)]),(3,[(1,1,2),(0,0,4)]),(1,[(1,1,3)]),(8,[(1,2,3)]),(7,[(1,0,2)]),(4,[(0,0,2)]),(5,[(0,0,2)]),(0,[(3,1,2)]),(8,[(1,2,3),(0,0,4)]),(7,[(1,0,2),(0,1,4)]),(3,[(1,1,2),(3,0,4)]),(6,[(0,0,2)]),(5,[(3,0,2),(2,1,4)]),(4,[(3,0,2),(2,1,4)]),(0,[(1,1,2),(2,0,4)]),(4,[(3,0,2)]),(5,[(3,0,2)]),(8,[(1,2,3),(3,0,4)]),(7,[(1,0,2),(3,1,4)])]
def n74_t : Tabs := (n74_C.map (mkCut true n74_Z),[],[[]],[1,7,9,11,12,13,14,15,17,18,23,31],[0,2,3,4,5,6,8,10,16,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_tp : TabsP true n74_R n74_T n74_t :=
  mkTabsP (cutsGood n74_Z_ok (by decide +kernel)) (by decide +kernel)
def n74_PM : List Nat := [2,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x800000,0x80000000]
def n74_QM : List Nat := [1,4,8,16,32,64,0x100,0x400,0x10000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n74_C16 := toC16 n74_t.cuts
def n74_K16 := toC16 (n74_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_cfg : DagCfg true n74_R n74_T n74_E n74_t 63 63 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n74_PM n74_QM n74_C16 n74_K16 := mkDagCfg n74_B n74_tp (by decide +kernel)
def n74_d5_0 : List (List Nat) := [[w87,w102,w155,w189,w201,w208],[w4,w87,w102,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l5_0 : LevelN true n74_T 5 n74_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x37e8b]) n74_cfg (LevelN_nil true n74_T 4) rfl rfl (by decide +kernel)
def n74_d5 : List (List Nat) := n74_d5_0
theorem n74_l5 : LevelN true n74_T 5 n74_d5 := n74_l5_0
def n74_x5 := toC16 n74_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len5 : 2 = n74_d5.length := by decide +kernel
def n74_d6_0 : List (List Nat) := [[w87,w102,w155,w189,w204,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l6_0 : LevelN true n74_T 6 n74_d6_0 :=
  levelStep_fast (nl := 2) (nx := n74_x5) (hintWords 128 9 [0x2e72b9b376e45c37,0x374addbb7702dbb7,0x6f01bbf70ddbb7]) n74_cfg n74_l5 n74_len5 rfl (by decide +kernel)
def n74_d6 : List (List Nat) := n74_d6_0
theorem n74_l6 : LevelN true n74_T 6 n74_d6 := n74_l6_0
def n74_x6 := toC16 n74_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len6 : 1 = n74_d6.length := by decide +kernel
def n74_d7_0 : List (List Nat) := [[w11,w102,w125,w155,w189,w208],[w102,w125,w155,w189,w190,w208],[w32,w102,w125,w155,w189,w208],[w102,w125,w155,w157,w189,w208],[w100,w102,w125,w155,w189,w204,w208],[w75,w102,w125,w155,w189,w204,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l7_0 : LevelN true n74_T 7 n74_d7_0 :=
  levelStep_fast (nl := 1) (nx := n74_x6) (hintWords 64 10 [0x1041841042c4104,0x284104444104384,0x104104104204104,0x2d2484104105144,0x10410b2cb2cb2cb,0x51450b4d32cb104,0x4d3544104110114,0x4d3510104104115,0x298284104110114,0x10410a118298298,0x28710410410a104,0x10411a69a698659,0x6ce104104111104,0x11c10410411b659,0x65968b104104108,0x48410410410411a,0x2cb08b104144104,0x3a03a046000b2cb,0x104109704104460,0x845885892848704,0x2cb2cb2cb2cb2d2,0x68b8a22cb1042cb,0x81c10471a81a69a,0x69c1041047208a2,0x2848847216a289a,0x2a528a94a2a52a5,0x10428394a28194a,0x9d45145259a62a5,0x10440e9d19ce9d1,0x1101041279a69d0,0x210526994404104,0x1664a8250104104,0x1041261104a8166,0x104bac36cb6caec,0xc70befb0b12e104,0xb8410410410412c,0x133104132b4412d,0x104134135d04104,0x36eff6baeaebbae,0xb8a12e104104b2e,0x104b8413bbb0bef,0x13cd84136104104,0x13ef44104125104,0x13d]) n74_cfg n74_l6 n74_len6 rfl (by decide +kernel)
def n74_d7 : List (List Nat) := n74_d7_0
theorem n74_l7 : LevelN true n74_T 7 n74_d7 := n74_l7_0
def n74_x7 := toC16 n74_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len7 : 6 = n74_d7.length := by decide +kernel
def n74_d8_0 : List (List Nat) := [[w102,w125,w155,w177,w189,w208],[w22,w102,w125,w155,w189,w208],[w102,w125,w155,w189,w197,w208],[w6,w102,w125,w155,w189,w208],[w102,w125,w155,w189,w204,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l8_0 : LevelN true n74_T 8 n74_d8_0 :=
  levelStep_fast (nl := 6) (nx := n74_x7) (hintWords 128 9 [0xc162c58b162c78b,0xb162c58b162c58b,0xc1830581022c58b,0xe162c58b163c58c,0xb1e0408f203c790,0x1023080c184058a,0xb16fc58b163458c,0x10162c2810a0490b,0xa142850a1458081,0xa162c597142850e,0xa143450a150050a,0xb142890a0a08282,0xb162c58a145c58a,0xb040850b142c50c,0x17385cb9c183060c,0x2187060c385c102,0xb162ce820470602,0x41a2c58b162c58b,0x1e3c2c58b162c58b,0xd081069a3e7cd0b,0x1f1c2c5841610f8b,0xc16342041a7cf1e,0x1e3c6a08b1610584,0xb087820d1628223,0xa142c2053c14212,0x24142820e142820a,0x418285048428504,0x40a14529141058b,0xb142c5122428505,0xb161050a162858a,0x2448505a9522868b,0x2452a520d0810694,0xd54a54941a1020d,0xc18ad5ab5611484,0x4150c684083460c,0x305ebd80b882820b,0x2b1a1020d183060c,0x2f56395ab083822b,0xd1a3020d1a355af,0xd08317af183468d,0x1260117af5e1068c,0x9040abc284]) n74_cfg n74_l7 n74_len7 rfl (by decide +kernel)
def n74_d8 : List (List Nat) := n74_d8_0
theorem n74_l8 : LevelN true n74_T 8 n74_d8 := n74_l8_0
def n74_x8 := toC16 n74_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len8 : 5 = n74_d8.length := by decide +kernel
def n74_d9_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_l9_0 : LevelN true n74_T 9 n74_d9_0 :=
  levelStep_fast (nl := 5) (nx := n74_x8) (hintWords 128 9 [0xd1901f8c1c3870e,0xe18482852436141,0x50a3868e1c3460e,0x120a1460d190c68e,0x241428d]) n74_cfg n74_l8 n74_len8 rfl (by decide +kernel)
def n74_d9 : List (List Nat) := n74_d9_0
theorem n74_l9 : LevelN true n74_T 9 n74_d9 := n74_l9_0
def n74_x9 := toC16 n74_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_len9 : 1 = n74_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n74_L : LowN true n74_R n74_T 10 :=
  lowSearch n74_B n74_l9 (by decide +kernel)

def n80_T : Nat := 0x8b808b808b808b8
def n80_R : List Nat := [0,1,2,3]
def n80_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_B : baseOK n80_T n80_R n80_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s0 : SliceProp true n80_R n80_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n80_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_s1 : SliceProp true n80_R n80_T (0xff,3,[0,2,1],false) :=
  mkSlice (w := 0) n80_B n4_B n4_L (by decide +kernel)
def n80_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xff,3,[0,2,1],false)]
theorem n80_Z_ok : ∀ s ∈ n80_Z, SliceProp true n80_R n80_T s := by
  simp only [n80_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n80_s0
  · exact n80_s1
def n80_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n80_t : Tabs := (n80_C.map (mkCut true n80_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_tp : TabsP true n80_R n80_T n80_t :=
  mkTabsP (cutsGood n80_Z_ok (by decide +kernel)) (by decide +kernel)
def n80_PM : List Nat := [8,16,32,0x80,0x800]
def n80_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n80_C16 := toC16 n80_t.cuts
def n80_K16 := toC16 (n80_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_cfg : DagCfg true n80_R n80_T n80_E n80_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n80_PM n80_QM n80_C16 n80_K16 := mkDagCfg n80_B n80_tp (by decide +kernel)
def n80_d3_0 : List (List Nat) := [[w86,w125,w155,w189],[w9,w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l3_0 : LevelN true n80_T 3 n80_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n80_cfg (LevelN_nil true n80_T 2) rfl rfl (by decide +kernel)
def n80_d3 : List (List Nat) := n80_d3_0
theorem n80_l3 : LevelN true n80_T 3 n80_d3 := n80_l3_0
def n80_x3 := toC16 n80_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len3 : 2 = n80_d3.length := by decide +kernel
def n80_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_l4_0 : LevelN true n80_T 4 n80_d4_0 :=
  levelStep_fast (nl := 2) (nx := n80_x3) (hintWords 4 32 [0xd2]) n80_cfg n80_l3 n80_len3 rfl (by decide +kernel)
def n80_d4 : List (List Nat) := n80_d4_0
theorem n80_l4 : LevelN true n80_T 4 n80_d4 := n80_l4_0
def n80_x4 := toC16 n80_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_len4 : 1 = n80_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n80_L : LowN true n80_R n80_T 5 :=
  lowSearch n80_B n80_l4 (by decide +kernel)

def n82_T : Nat := 0x88ba88ba88ba88ba
def n82_R : List Nat := [0,1,2,3]
def n82_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_B : baseOK n82_T n82_R n82_E = true := by decide +kernel
def n82_Z : List SliceD := []
theorem n82_Z_ok : ∀ s ∈ n82_Z, SliceProp true n82_R n82_T s := by simp [n82_Z]
def n82_C : List (Nat × List (Nat × Nat × Nat)) := []
def n82_t : Tabs := (n82_C.map (mkCut true n82_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_tp : TabsP true n82_R n82_T n82_t :=
  mkTabsP (cutsGood n82_Z_ok (by decide +kernel)) (by decide +kernel)
def n82_PM : List Nat := [2,8,16,32,0x80,0x800,0x8000]
def n82_QM : List Nat := [1,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n82_C16 := toC16 n82_t.cuts
def n82_K16 := toC16 (n82_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_cfg : DagCfg true n82_R n82_T n82_E n82_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n82_PM n82_QM n82_C16 n82_K16 := mkDagCfg n82_B n82_tp (by decide +kernel)
def n82_d3_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_l3_0 : LevelN true n82_T 3 n82_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n82_cfg (LevelN_nil true n82_T 2) rfl rfl (by decide +kernel)
def n82_d3 : List (List Nat) := n82_d3_0
theorem n82_l3 : LevelN true n82_T 3 n82_d3 := n82_l3_0
def n82_x3 := toC16 n82_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_len3 : 1 = n82_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n82_L : LowN true n82_R n82_T 4 :=
  lowSearch n82_B n82_l3 (by decide +kernel)

def n83_T : Nat := 0x88bafaba88bafaba
def n83_R : List Nat := [0,1,2,3,4]
def n83_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,6,14),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_B : baseOK n83_T n83_R n83_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s0 : SliceProp true n83_R n83_T (0x55555555,4,[2,3,1,4],false) :=
  mkSlice (w := 0) n83_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s1 : SliceProp true n83_R n83_T (0xf0f0f0f0,5,[4,3,1,0],true) :=
  mkSlice (w := 4) n83_B n80_B n80_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s2 : SliceProp true n83_R n83_T (0xff00ff00,4,[0,1,2,4],false) :=
  mkSlice (w := 8) n83_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_s3 : SliceProp true n83_R n83_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n83_B n82_B n82_L (by decide +kernel)
def n83_Z : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0xf0f0f0f0,5,[4,3,1,0],true),(0xff00ff00,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n83_Z_ok : ∀ s ∈ n83_Z, SliceProp true n83_R n83_T s := by
  simp only [n83_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n83_s0
  · exact n83_s1
  · exact n83_s2
  · exact n83_s3
def n83_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[(2,2,3)]),(1,[]),(3,[]),(1,[(0,0,1)]),(1,[(3,0,1)])]
def n83_t : Tabs := (n83_C.map (mkCut true n83_Z),[],[[]],[1,3,4,5,7,9,11,12,13,14,15,17,19,20,21,23,27,31],[0,2,6,8,10,16,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_tp : TabsP true n83_R n83_T n83_t :=
  mkTabsP (cutsGood n83_Z_ok (by decide +kernel)) (by decide +kernel)
def n83_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n83_QM : List Nat := [1,4,64,0x100,0x400,0x10000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n83_C16 := toC16 n83_t.cuts
def n83_K16 := toC16 (n83_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_cfg : DagCfg true n83_R n83_T n83_E n83_t 7 7 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n83_PM n83_QM n83_C16 n83_K16 := mkDagCfg n83_B n83_tp (by decide +kernel)
def n83_d3_0 : List (List Nat) := [[w88,w102,w155,w185]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l3_0 : LevelN true n83_T 3 n83_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n83_cfg (LevelN_nil true n83_T 2) rfl rfl (by decide +kernel)
def n83_d3 : List (List Nat) := n83_d3_0
theorem n83_l3 : LevelN true n83_T 3 n83_d3 := n83_l3_0
def n83_x3 := toC16 n83_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len3 : 1 = n83_d3.length := by decide +kernel
def n83_d4_0 : List (List Nat) := [[w67,w102,w125,w185,w189],[w3,w67,w102,w125,w189],[w102,w132,w155,w189,w208],[w88,w102,w155,w189,w208],[w73,w102,w125,w155,w185],[w102,w122,w125,w155,w185],[w3,w54,w102,w125,w155],[w50,w102,w125,w189,w208],[w55,w102,w125,w155,w208],[w10,w102,w125,w189,w208],[w10,w102,w125,w185,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l4_0 : LevelN true n83_T 4 n83_d4_0 :=
  levelStep_fast (nl := 1) (nx := n83_x3) (hintWords 8 21 [63]) n83_cfg n83_l3 n83_len3 rfl (by decide +kernel)
def n83_d4 : List (List Nat) := n83_d4_0
theorem n83_l4 : LevelN true n83_T 4 n83_d4 := n83_l4_0
def n83_x4 := toC16 n83_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len4 : 11 = n83_d4.length := by decide +kernel
def n83_d5_0 : List (List Nat) := [[w102,w125,w142,w155,w189,w208],[w64,w102,w125,w155,w189,w208],[w67,w102,w125,w189,w208],[w73,w102,w125,w155,w189,w208],[w76,w102,w125,w155,w189,w208],[w102,w122,w125,w155,w189,w208],[w54,w102,w125,w155,w189,w208],[w102,w124,w125,w155,w189,w208],[w59,w102,w125,w155,w189,w208],[w102,w125,w155,w185,w189,w208],[w102,w125,w155,w185,w189],[w3,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l5_0 : LevelN true n83_T 5 n83_d5_0 :=
  levelStep_fast (nl := 11) (nx := n83_x4) (hintWords 32 12 [0x70dac5a92838062,0x2858b09ca480de1,0xa0c121081204b1,13]) n83_cfg n83_l4 n83_len4 rfl (by decide +kernel)
def n83_d5 : List (List Nat) := n83_d5_0
theorem n83_l5 : LevelN true n83_T 5 n83_d5 := n83_l5_0
def n83_x5 := toC16 n83_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len5 : 12 = n83_d5.length := by decide +kernel
def n83_d6_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_l6_0 : LevelN true n83_T 6 n83_d6_0 :=
  levelStep_fast (nl := 12) (nx := n83_x5) (hintWords 32 12 [0x812300c60400e0,0xb06318d6020140,0x20c6108de4239a1,0xc8818c064]) n83_cfg n83_l5 n83_len5 rfl (by decide +kernel)
def n83_d6 : List (List Nat) := n83_d6_0
theorem n83_l6 : LevelN true n83_T 6 n83_d6 := n83_l6_0
def n83_x6 := toC16 n83_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_len6 : 1 = n83_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n83_L : LowN true n83_R n83_T 7 :=
  lowSearch n83_B n83_l6 (by decide +kernel)

def n101_T : Nat := 0xbcbcbcbcbcbcbcbc
def n101_R : List Nat := [0,1,2]
def n101_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_B : baseOK n101_T n101_R n101_E = true := by decide +kernel
def n101_Z : List SliceD := []
theorem n101_Z_ok : ∀ s ∈ n101_Z, SliceProp true n101_R n101_T s := by simp [n101_Z]
def n101_C : List (Nat × List (Nat × Nat × Nat)) := []
def n101_t : Tabs := (n101_C.map (mkCut true n101_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_tp : TabsP true n101_R n101_T n101_t :=
  mkTabsP (cutsGood n101_Z_ok (by decide +kernel)) (by decide +kernel)
def n101_PM : List Nat := [4,8,16,32,0x80]
def n101_QM : List Nat := [1,2,64]
def n101_C16 := toC16 n101_t.cuts
def n101_K16 := toC16 (n101_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_cfg : DagCfg true n101_R n101_T n101_E n101_t 0 0 7 5 3 8 0x1249 0x7fff n101_PM n101_QM n101_C16 n101_K16 := mkDagCfg n101_B n101_tp (by decide +kernel)
def n101_d1_0 : List (List Nat) := [[w66,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l1_0 : LevelN true n101_T 1 n101_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n101_cfg (LevelN_nil true n101_T 0) rfl rfl (by decide +kernel)
def n101_d1 : List (List Nat) := n101_d1_0
theorem n101_l1 : LevelN true n101_T 1 n101_d1 := n101_l1_0
def n101_x1 := toC16 n101_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len1 : 1 = n101_d1.length := by decide +kernel
def n101_d2_0 : List (List Nat) := [[w86,w125,w155],[w64,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l2_0 : LevelN true n101_T 2 n101_d2_0 :=
  levelStep_fast (nl := 1) (nx := n101_x1) (hintWords 2 64 [1]) n101_cfg n101_l1 n101_len1 rfl (by decide +kernel)
def n101_d2 : List (List Nat) := n101_d2_0
theorem n101_l2 : LevelN true n101_T 2 n101_d2 := n101_l2_0
def n101_x2 := toC16 n101_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len2 : 2 = n101_d2.length := by decide +kernel
def n101_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_l3_0 : LevelN true n101_T 3 n101_d3_0 :=
  levelStep_fast (nl := 2) (nx := n101_x2) (hintWords 4 32 [0xe4]) n101_cfg n101_l2 n101_len2 rfl (by decide +kernel)
def n101_d3 : List (List Nat) := n101_d3_0
theorem n101_l3 : LevelN true n101_T 3 n101_d3 := n101_l3_0
def n101_x3 := toC16 n101_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_len3 : 1 = n101_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n101_L : LowN true n101_R n101_T 4 :=
  lowSearch n101_B n101_l3 (by decide +kernel)

def n102_T : Nat := 0x6e606e606e606e6
def n102_R : List Nat := [0,1,2,3]
def n102_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_B : baseOK n102_T n102_R n102_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s0 : SliceProp true n102_R n102_T (0xaaaa,3,[3,1,2],true) :=
  mkSlice (w := 1) n102_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s1 : SliceProp true n102_R n102_T (0xcccc,3,[3,0,2],true) :=
  mkSlice (w := 2) n102_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s2 : SliceProp true n102_R n102_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n102_B n101_B n101_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_s3 : SliceProp true n102_R n102_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n102_B n10_B n10_L (by decide +kernel)
def n102_Z : List SliceD := [(0xaaaa,3,[3,1,2],true),(0xcccc,3,[3,0,2],true),(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n102_Z_ok : ∀ s ∈ n102_Z, SliceProp true n102_R n102_T s := by
  simp only [n102_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n102_s0
  · exact n102_s1
  · exact n102_s2
  · exact n102_s3
def n102_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[(0,0,2),(2,1,3)]),(2,[(0,0,1)]),(2,[]),(2,[(3,0,1)])]
def n102_t : Tabs := (n102_C.map (mkCut true n102_Z),[],[[],[0]],[1,2,5,6,7,9,10],[0,3,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_tp : TabsP true n102_R n102_T n102_t :=
  mkTabsP (cutsGood n102_Z_ok (by decide +kernel)) (by decide +kernel)
def n102_PM : List Nat := [2,4,32,64,0x80,0x200,0x400]
def n102_QM : List Nat := [1,8,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n102_C16 := toC16 n102_t.cuts
def n102_K16 := toC16 (n102_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_cfg : DagCfg true n102_R n102_T n102_E n102_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n102_PM n102_QM n102_C16 n102_K16 := mkDagCfg n102_B n102_tp (by decide +kernel)
def n102_d3_0 : List (List Nat) := [[w47,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l3_0 : LevelN true n102_T 3 n102_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [3]) n102_cfg (LevelN_nil true n102_T 2) rfl rfl (by decide +kernel)
def n102_d3 : List (List Nat) := n102_d3_0
theorem n102_l3 : LevelN true n102_T 3 n102_d3 := n102_l3_0
def n102_x3 := toC16 n102_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len3 : 1 = n102_d3.length := by decide +kernel
def n102_d4_0 : List (List Nat) := [[w86,w102,w125,w155,w189],[w91,w102,w125,w155,w189],[w22,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l4_0 : LevelN true n102_T 4 n102_d4_0 :=
  levelStep_fast (nl := 1) (nx := n102_x3) (hintWords 16 16 [0x6504821]) n102_cfg n102_l3 n102_len3 rfl (by decide +kernel)
def n102_d4 : List (List Nat) := n102_d4_0
theorem n102_l4 : LevelN true n102_T 4 n102_d4 := n102_l4_0
def n102_x4 := toC16 n102_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len4 : 3 = n102_d4.length := by decide +kernel
def n102_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_l5_0 : LevelN true n102_T 5 n102_d5_0 :=
  levelStep_fast (nl := 3) (nx := n102_x4) (hintWords 16 16 [0x2c2b101019181217,0x502020]) n102_cfg n102_l4 n102_len4 rfl (by decide +kernel)
def n102_d5 : List (List Nat) := n102_d5_0
theorem n102_l5 : LevelN true n102_T 5 n102_d5 := n102_l5_0
def n102_x5 := toC16 n102_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_len5 : 1 = n102_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n102_L : LowN true n102_R n102_T 6 :=
  lowSearch n102_B n102_l5 (by decide +kernel)

def n103_T : Nat := 0x88e888e888e888e8
def n103_R : List Nat := [0,1,2,3]
def n103_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_B : baseOK n103_T n103_R n103_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_s0 : SliceProp true n103_R n103_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n103_B n70_B n70_L (by decide +kernel)
def n103_Z : List SliceD := [(0xff,4,[0,1,2],false)]
theorem n103_Z_ok : ∀ s ∈ n103_Z, SliceProp true n103_R n103_T s := by
  simp only [n103_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n103_s0
def n103_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n103_t : Tabs := (n103_C.map (mkCut true n103_Z),[],[],[3,5,6,7,11,15],[0,1,2,4,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_tp : TabsP true n103_R n103_T n103_t :=
  mkTabsP (cutsGood n103_Z_ok (by decide +kernel)) (by decide +kernel)
def n103_PM : List Nat := [8,32,64,0x80,0x800,0x8000]
def n103_QM : List Nat := [1,2,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n103_C16 := toC16 n103_t.cuts
def n103_K16 := toC16 (n103_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_cfg : DagCfg true n103_R n103_T n103_E n103_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n103_PM n103_QM n103_C16 n103_K16 := mkDagCfg n103_B n103_tp (by decide +kernel)
def n103_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_l4_0 : LevelN true n103_T 4 n103_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n103_cfg (LevelN_nil true n103_T 3) rfl rfl (by decide +kernel)
def n103_d4 : List (List Nat) := n103_d4_0
theorem n103_l4 : LevelN true n103_T 4 n103_d4 := n103_l4_0
def n103_x4 := toC16 n103_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_len4 : 1 = n103_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n103_L : LowN true n103_R n103_T 5 :=
  lowSearch n103_B n103_l4 (by decide +kernel)

def n104_T : Nat := 0xe8bce8bce8bce8bc
def n104_R : List Nat := [0,1,2,3]
def n104_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_B : baseOK n104_T n104_R n104_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s0 : SliceProp true n104_R n104_T (0x5555,6,[1,2,3],false) :=
  mkSlice (w := 0) n104_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s1 : SliceProp true n104_R n104_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n104_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s2 : SliceProp true n104_R n104_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n104_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s3 : SliceProp true n104_R n104_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n104_B n101_B n101_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_s4 : SliceProp true n104_R n104_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n104_B n70_B n70_L (by decide +kernel)
def n104_Z : List SliceD := [(0x5555,6,[1,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f0,4,[1,3,0],true),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n104_Z_ok : ∀ s ∈ n104_Z, SliceProp true n104_R n104_T s := by
  simp only [n104_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n104_s0
  · exact n104_s1
  · exact n104_s2
  · exact n104_s3
  · exact n104_s4
def n104_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(1,[]),(2,[]),(3,[]),(0,[]),(0,[(0,0,1)])]
def n104_t : Tabs := (n104_C.map (mkCut true n104_Z),[],[],[2,3,4,5,7,11,13,14,15],[0,1,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_tp : TabsP true n104_R n104_T n104_t :=
  mkTabsP (cutsGood n104_Z_ok (by decide +kernel)) (by decide +kernel)
def n104_PM : List Nat := [4,8,16,32,0x80,0x800,0x2000,0x4000,0x8000]
def n104_QM : List Nat := [1,2,64,0x100,0x200,0x400,0x1000]
def n104_C16 := toC16 n104_t.cuts
def n104_K16 := toC16 (n104_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_cfg : DagCfg true n104_R n104_T n104_E n104_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n104_PM n104_QM n104_C16 n104_K16 := mkDagCfg n104_B n104_tp (by decide +kernel)
def n104_d6_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_l6_0 : LevelN true n104_T 6 n104_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0xca36310389484c,0x2019]) n104_cfg (LevelN_nil true n104_T 5) rfl rfl (by decide +kernel)
def n104_d6 : List (List Nat) := n104_d6_0
theorem n104_l6 : LevelN true n104_T 6 n104_d6 := n104_l6_0
def n104_x6 := toC16 n104_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_len6 : 1 = n104_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n104_L : LowN true n104_R n104_T 7 :=
  lowSearch n104_B n104_l6 (by decide +kernel)

def n105_T : Nat := 0x8086ee868086ee86
def n105_R : List Nat := [0,1,2,3,4]
def n105_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,3,11),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_B : baseOK n105_T n105_R n105_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s0 : SliceProp true n105_R n105_T (0x55555555,4,[1,3,2,4],false) :=
  mkSlice (w := 0) n105_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s1 : SliceProp true n105_R n105_T (0xaaaaaaaa,6,[4,3,1,2],true) :=
  mkSlice (w := 1) n105_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s2 : SliceProp true n105_R n105_T (0x33333333,4,[0,3,2,4],false) :=
  mkSlice (w := 0) n105_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s3 : SliceProp true n105_R n105_T (0xcccccccc,6,[4,3,0,2],true) :=
  mkSlice (w := 2) n105_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s4 : SliceProp true n105_R n105_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n105_B n102_B n102_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s5 : SliceProp true n105_R n105_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n105_B n103_B n103_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s6 : SliceProp true n105_R n105_T (0xff,6,[0,1,2],false) :=
  mkSlice (w := 0) n105_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s7 : SliceProp true n105_R n105_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n105_B n72_B n72_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s8 : SliceProp true n105_R n105_T (0xffff,7,[3,0,1,2],false) :=
  mkSlice (w := 0) n105_B n104_B n104_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_s9 : SliceProp true n105_R n105_T (0xffff0000,7,[0,1,2,3],false) :=
  mkSlice (w := 16) n105_B n45_B n45_L (by decide +kernel)
def n105_Z : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,6,[4,3,1,2],true),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,6,[4,3,0,2],true),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff,6,[0,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,7,[3,0,1,2],false),(0xffff0000,7,[0,1,2,3],false)]
theorem n105_Z_ok : ∀ s ∈ n105_Z, SliceProp true n105_R n105_T s := by
  simp only [n105_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n105_s0
  · exact n105_s1
  · exact n105_s2
  · exact n105_s3
  · exact n105_s4
  · exact n105_s5
  · exact n105_s6
  · exact n105_s7
  · exact n105_s8
  · exact n105_s9
def n105_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(0,[]),(8,[(1,1,2)]),(2,[]),(8,[(1,1,3)]),(8,[(3,1,3)]),(8,[]),(8,[(0,1,2)]),(8,[(2,1,2)]),(8,[(3,1,2)]),(8,[(0,1,3)]),(8,[(2,1,3)]),(3,[]),(1,[]),(4,[]),(8,[(0,1,2),(2,3,4)]),(1,[(1,2,3)]),(5,[]),(4,[(0,0,1)]),(6,[]),(6,[(0,0,1)]),(9,[(0,0,1)]),(8,[(2,1,2),(1,3,4)]),(8,[(2,2,3),(2,1,4)]),(1,[(2,2,3)]),(4,[(2,0,1)]),(9,[(2,1,2),(2,0,4)]),(6,[(2,0,2)]),(3,[(2,2,3)]),(9,[(2,0,2)]),(9,[])]
def n105_t : Tabs := (n105_C.map (mkCut true n105_Z),[],[[],[0]],[1,2,7,9,10,11,13,14,15,17,18,23,31],[0,3,4,5,6,8,12,16,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_tp : TabsP true n105_R n105_T n105_t :=
  mkTabsP (cutsGood n105_Z_ok (by decide +kernel)) (by decide +kernel)
def n105_PM : List Nat := [2,4,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x800000,0x80000000]
def n105_QM : List Nat := [1,8,16,32,64,0x100,0x1000,0x10000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n105_C16 := toC16 n105_t.cuts
def n105_K16 := toC16 (n105_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_cfg : DagCfg true n105_R n105_T n105_E n105_t 31 31 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n105_PM n105_QM n105_C16 n105_K16 := mkDagCfg n105_B n105_tp (by decide +kernel)
def n105_d6_0 : List (List Nat) := [[w86,w102,w125,w155,w170,w189,w208],[w94,w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l6_0 : LevelN true n105_T 6 n105_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [0xb04611042183c21,0x184c1b8661004a1,0xd5f310e031]) n105_cfg (LevelN_nil true n105_T 5) rfl rfl (by decide +kernel)
def n105_d6 : List (List Nat) := n105_d6_0
theorem n105_l6 : LevelN true n105_T 6 n105_d6 := n105_l6_0
def n105_x6 := toC16 n105_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len6 : 2 = n105_d6.length := by decide +kernel
def n105_d7_0 : List (List Nat) := [[w86,w102,w125,w155,w189,w208],[w22,w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l7_0 : LevelN true n105_T 7 n105_d7_0 :=
  levelStep_fast (nl := 2) (nx := n105_x6) (hintWords 64 10 [0x45f38124d0c8301,0x10144c1392441,0x1871c11c71814d4,0x34134330134d34d,0x1c11c1341341481,0x1c3303303483303,0x1c71c75125121c3,0x4a4411d51c71c7,0x11146245104c451,0x1814d1001011441,0x34134118b2c12cb,0x4d051391451441,0x45144e44b04b04d,0x44b2cb2dc6dc6d1,0x2cb2cb2d1391451,0xb74b2cb]) n105_cfg n105_l6 n105_len6 rfl (by decide +kernel)
def n105_d7 : List (List Nat) := n105_d7_0
theorem n105_l7 : LevelN true n105_T 7 n105_d7 := n105_l7_0
def n105_x7 := toC16 n105_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len7 : 2 = n105_d7.length := by decide +kernel
def n105_d8_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_l8_0 : LevelN true n105_T 8 n105_d8_0 :=
  levelStep_fast (nl := 2) (nx := n105_x7) (hintWords 64 10 [0x3533a034e34c35f,0x3a230e186186353,0x4ce186186313313,0x1861861861864ce,0x19e]) n105_cfg n105_l7 n105_len7 rfl (by decide +kernel)
def n105_d8 : List (List Nat) := n105_d8_0
theorem n105_l8 : LevelN true n105_T 8 n105_d8 := n105_l8_0
def n105_x8 := toC16 n105_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_len8 : 1 = n105_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n105_L : LowN true n105_R n105_T 9 :=
  lowSearch n105_B n105_l8 (by decide +kernel)

def n108_T : Nat := 0x828a828a828a828a
def n108_R : List Nat := [0,1,2,3]
def n108_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_B : baseOK n108_T n108_R n108_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_s0 : SliceProp true n108_R n108_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n108_B n8_B n8_L (by decide +kernel)
def n108_Z : List SliceD := [(0xaaaa,4,[3,2,1],true)]
theorem n108_Z_ok : ∀ s ∈ n108_Z, SliceProp true n108_R n108_T s := by
  simp only [n108_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n108_s0
def n108_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n108_t : Tabs := (n108_C.map (mkCut true n108_Z),[],[],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_tp : TabsP true n108_R n108_T n108_t :=
  mkTabsP (cutsGood n108_Z_ok (by decide +kernel)) (by decide +kernel)
def n108_PM : List Nat := [2,8,0x80,0x200,0x8000]
def n108_QM : List Nat := [1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n108_C16 := toC16 n108_t.cuts
def n108_K16 := toC16 (n108_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_cfg : DagCfg true n108_R n108_T n108_E n108_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n108_PM n108_QM n108_C16 n108_K16 := mkDagCfg n108_B n108_tp (by decide +kernel)
def n108_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_l4_0 : LevelN true n108_T 4 n108_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n108_cfg (LevelN_nil true n108_T 3) rfl rfl (by decide +kernel)
def n108_d4 : List (List Nat) := n108_d4_0
theorem n108_l4 : LevelN true n108_T 4 n108_d4 := n108_l4_0
def n108_x4 := toC16 n108_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_len4 : 1 = n108_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n108_L : LowN true n108_R n108_T 5 :=
  lowSearch n108_B n108_l4 (by decide +kernel)

def n109_T : Nat := 0x6e6e6e6e6e6e6e6e
def n109_R : List Nat := [0,1,2]
def n109_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_B : baseOK n109_T n109_R n109_E = true := by decide +kernel
def n109_Z : List SliceD := []
theorem n109_Z_ok : ∀ s ∈ n109_Z, SliceProp true n109_R n109_T s := by simp [n109_Z]
def n109_C : List (Nat × List (Nat × Nat × Nat)) := []
def n109_t : Tabs := (n109_C.map (mkCut true n109_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_tp : TabsP true n109_R n109_T n109_t :=
  mkTabsP (cutsGood n109_Z_ok (by decide +kernel)) (by decide +kernel)
def n109_PM : List Nat := [2,4,8,32,64]
def n109_QM : List Nat := [1,16,0x80]
def n109_C16 := toC16 n109_t.cuts
def n109_K16 := toC16 (n109_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_cfg : DagCfg true n109_R n109_T n109_E n109_t 0 0 7 5 3 8 0x1249 0x7fff n109_PM n109_QM n109_C16 n109_K16 := mkDagCfg n109_B n109_tp (by decide +kernel)
def n109_d1_0 : List (List Nat) := [[w94,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l1_0 : LevelN true n109_T 1 n109_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n109_cfg (LevelN_nil true n109_T 0) rfl rfl (by decide +kernel)
def n109_d1 : List (List Nat) := n109_d1_0
theorem n109_l1 : LevelN true n109_T 1 n109_d1 := n109_l1_0
def n109_x1 := toC16 n109_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len1 : 1 = n109_d1.length := by decide +kernel
def n109_d2_0 : List (List Nat) := [[w91,w102,w125],[w22,w102,w125]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l2_0 : LevelN true n109_T 2 n109_d2_0 :=
  levelStep_fast (nl := 1) (nx := n109_x1) (hintWords 2 64 [1]) n109_cfg n109_l1 n109_len1 rfl (by decide +kernel)
def n109_d2 : List (List Nat) := n109_d2_0
theorem n109_l2 : LevelN true n109_T 2 n109_d2 := n109_l2_0
def n109_x2 := toC16 n109_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len2 : 2 = n109_d2.length := by decide +kernel
def n109_d3_0 : List (List Nat) := [[w102,w125,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_l3_0 : LevelN true n109_T 3 n109_d3_0 :=
  levelStep_fast (nl := 2) (nx := n109_x2) (hintWords 4 32 [0xe4]) n109_cfg n109_l2 n109_len2 rfl (by decide +kernel)
def n109_d3 : List (List Nat) := n109_d3_0
theorem n109_l3 : LevelN true n109_T 3 n109_d3 := n109_l3_0
def n109_x3 := toC16 n109_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_len3 : 1 = n109_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n109_L : LowN true n109_R n109_T 4 :=
  lowSearch n109_B n109_l3 (by decide +kernel)

def n110_T : Nat := 0x2acc2acc2acc2acc
def n110_R : List Nat := [0,1,2,3]
def n110_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_B : baseOK n110_T n110_R n110_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_s0 : SliceProp true n110_R n110_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n110_B n109_B n109_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_s1 : SliceProp true n110_R n110_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n110_B n4_B n4_L (by decide +kernel)
def n110_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n110_Z_ok : ∀ s ∈ n110_Z, SliceProp true n110_R n110_T s := by
  simp only [n110_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n110_s0
  · exact n110_s1
def n110_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n110_t : Tabs := (n110_C.map (mkCut true n110_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_tp : TabsP true n110_R n110_T n110_t :=
  mkTabsP (cutsGood n110_Z_ok (by decide +kernel)) (by decide +kernel)
def n110_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n110_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n110_C16 := toC16 n110_t.cuts
def n110_K16 := toC16 (n110_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_cfg : DagCfg true n110_R n110_T n110_E n110_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n110_PM n110_QM n110_C16 n110_K16 := mkDagCfg n110_B n110_tp (by decide +kernel)
def n110_d4_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_l4_0 : LevelN true n110_T 4 n110_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xc854]) n110_cfg (LevelN_nil true n110_T 3) rfl rfl (by decide +kernel)
def n110_d4 : List (List Nat) := n110_d4_0
theorem n110_l4 : LevelN true n110_T 4 n110_d4 := n110_l4_0
def n110_x4 := toC16 n110_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_len4 : 1 = n110_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n110_L : LowN true n110_R n110_T 5 :=
  lowSearch n110_B n110_l4 (by decide +kernel)

def n111_T : Nat := 0x8382838283828382
def n111_R : List Nat := [0,1,2,3]
def n111_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_B : baseOK n111_T n111_R n111_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_s0 : SliceProp true n111_R n111_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n111_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_s1 : SliceProp true n111_R n111_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n111_B n109_B n109_L (by decide +kernel)
def n111_Z : List SliceD := [(0xff,4,[0,1,2],false),(0xff00,4,[1,2,0],true)]
theorem n111_Z_ok : ∀ s ∈ n111_Z, SliceProp true n111_R n111_T s := by
  simp only [n111_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n111_s0
  · exact n111_s1
def n111_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,2)]),(0,[(0,0,1)]),(0,[(2,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n111_t : Tabs := (n111_C.map (mkCut true n111_Z),[],[[],[1]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_tp : TabsP true n111_R n111_T n111_t :=
  mkTabsP (cutsGood n111_Z_ok (by decide +kernel)) (by decide +kernel)
def n111_PM : List Nat := [2,0x80,0x100,0x200,0x8000]
def n111_QM : List Nat := [1,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def n111_C16 := toC16 n111_t.cuts
def n111_K16 := toC16 (n111_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_cfg : DagCfg true n111_R n111_T n111_E n111_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n111_PM n111_QM n111_C16 n111_K16 := mkDagCfg n111_B n111_tp (by decide +kernel)
def n111_d3_0 : List (List Nat) := [[w102,w125,w162,w189],[w90,w102,w155,w189],[w102,w119,w181,w189],[w109,w125,w155,w189],[w89,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_l3_0 : LevelN true n111_T 3 n111_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n111_cfg (LevelN_nil true n111_T 2) rfl rfl (by decide +kernel)
def n111_d3 : List (List Nat) := n111_d3_0
theorem n111_l3 : LevelN true n111_T 3 n111_d3 := n111_l3_0
def n111_x3 := toC16 n111_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_len3 : 5 = n111_d3.length := by decide +kernel
def n111_d4_0 : List (List Nat) := [[w86,w102,w125,w155,w189],[w102,w125,w142,w155,w189],[w22,w102,w125,w155,w189],[w64,w102,w125,w155,w189],[w102,w119,w125,w155,w189],[w102,w125,w155,w181,w189],[w25,w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_l4_0 : LevelN true n111_T 4 n111_d4_0 :=
  levelStep_fast (nl := 5) (nx := n111_x3) (hintWords 32 12 [0x34e40802018820,0x820a08129080c1]) n111_cfg n111_l3 n111_len3 rfl (by decide +kernel)
def n111_d4 : List (List Nat) := n111_d4_0
theorem n111_l4 : LevelN true n111_T 4 n111_d4 := n111_l4_0
def n111_x4 := toC16 n111_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_len4 : 7 = n111_d4.length := by decide +kernel
def n111_d5_0 : List (List Nat) := [[w102,w125,w155,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_l5_0 : LevelN true n111_T 5 n111_d5_0 :=
  levelStep_fast (nl := 7) (nx := n111_x4) (hintWords 32 12 [0x8a5ee54107,0x80000028d62c20,0x2000000]) n111_cfg n111_l4 n111_len4 rfl (by decide +kernel)
def n111_d5 : List (List Nat) := n111_d5_0
theorem n111_l5 : LevelN true n111_T 5 n111_d5 := n111_l5_0
def n111_x5 := toC16 n111_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_len5 : 1 = n111_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n111_L : LowN true n111_R n111_T 6 :=
  lowSearch n111_B n111_l5 (by decide +kernel)

def n112_T : Nat := 0x8382cf8a8382cf8a
def n112_R : List Nat := [0,1,2,3,4]
def n112_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_B : baseOK n112_T n112_R n112_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s0 : SliceProp true n112_R n112_T (0x55555555,4,[3,1,2,4],false) :=
  mkSlice (w := 0) n112_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s1 : SliceProp true n112_R n112_T (0xaa00aa,4,[4,2,1],true) :=
  mkSlice (w := 1) n112_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s2 : SliceProp true n112_R n112_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n112_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s3 : SliceProp true n112_R n112_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n112_B n108_B n108_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s4 : SliceProp true n112_R n112_T (0xff00ff00,5,[4,2,0,1],true) :=
  mkSlice (w := 8) n112_B n110_B n110_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_s5 : SliceProp true n112_R n112_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n112_B n111_B n111_L (by decide +kernel)
def n112_Z : List SliceD := [(0x55555555,4,[3,1,2,4],false),(0xaa00aa,4,[4,2,1],true),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[4,2,0,1],true),(0xffff0000,6,[0,1,2,3],false)]
theorem n112_Z_ok : ∀ s ∈ n112_Z, SliceProp true n112_R n112_T s := by
  simp only [n112_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n112_s0
  · exact n112_s1
  · exact n112_s2
  · exact n112_s3
  · exact n112_s4
  · exact n112_s5
def n112_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[(0,1,2)]),(5,[(2,1,2)]),(5,[])]
def n112_t : Tabs := (n112_C.map (mkCut true n112_Z),[],[],[1,3,7,8,9,10,11,14,15,17,23,24,25,31],[0,2,4,5,6,12,13,16,18,19,20,21,22,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_tp : TabsP true n112_R n112_T n112_t :=
  mkTabsP (cutsGood n112_Z_ok (by decide +kernel)) (by decide +kernel)
def n112_PM : List Nat := [2,8,0x80,0x100,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x800000,0x1000000,0x2000000,0x80000000]
def n112_QM : List Nat := [1,4,16,32,64,0x1000,0x2000,0x10000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def n112_C16 := toC16 n112_t.cuts
def n112_K16 := toC16 (n112_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_cfg : DagCfg true n112_R n112_T n112_E n112_t 8 8 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n112_PM n112_QM n112_C16 n112_K16 := mkDagCfg n112_B n112_tp (by decide +kernel)
def n112_d6_0 : List (List Nat) := [[w102,w125,w155,w189,w208]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_l6_0 : LevelN true n112_T 6 n112_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x635041b118410408,0x37ffedb67f3f9659,27]) n112_cfg (LevelN_nil true n112_T 5) rfl rfl (by decide +kernel)
def n112_d6 : List (List Nat) := n112_d6_0
theorem n112_l6 : LevelN true n112_T 6 n112_d6 := n112_l6_0
def n112_x6 := toC16 n112_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_len6 : 1 = n112_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n112_L : LowN true n112_R n112_T 7 :=
  lowSearch n112_B n112_l6 (by decide +kernel)

def n131_T : Nat := 0xaa05faf50504c4c4
def n131_R : List Nat := [0,1,2,3,4,5]
def n131_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,16,24),(4,6,22),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_B : baseOK n131_T n131_R n131_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s0 : SliceProp true n131_R n131_T (0x5555555555555555,8,[1,5,3,2,4],false) :=
  mkSlice (w := 0) n131_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s1 : SliceProp true n131_R n131_T (0xaaaaaaaaaaaaaaaa,5,[5,3,2,1,4],false) :=
  mkSlice (w := 1) n131_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s2 : SliceProp true n131_R n131_T (0xcccccccccccccccc,7,[4,2,0,3,5],true) :=
  mkSlice (w := 2) n131_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s3 : SliceProp true n131_R n131_T (0xf0f0f0f0f0f0f0f0,5,[5,0,3,1,4],false) :=
  mkSlice (w := 4) n131_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s4 : SliceProp true n131_R n131_T (0xff00ff00ff00ff,5,[1,5,2,0,4],false) :=
  mkSlice (w := 0) n131_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s5 : SliceProp true n131_R n131_T (0xffff0000ffff,7,[2,5,3,0,1],false) :=
  mkSlice (w := 0) n131_B n64_B n64_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s6 : SliceProp true n131_R n131_T (0x3333333300000000,6,[4,2,0,3],true) :=
  mkSlice (w := 32) n131_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s7 : SliceProp true n131_R n131_T (0x9999999999999999,10,[5,3,0,2,4],false) :=
  mkEqSlice (src := 0) (dst := 1) n131_B n74_B n74_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s8 : SliceProp true n131_R n131_T (0x1111111111111111,7,[5,3,2,4],false) :=
  mkSlice (w := 0) n131_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s9 : SliceProp true n131_R n131_T (0x4444444444444444,4,[4,3,5,2],true) :=
  mkSlice (w := 2) n131_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s10 : SliceProp true n131_R n131_T (0x505050505050505,5,[1,4,5,3],false) :=
  mkSlice (w := 0) n131_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s11 : SliceProp true n131_R n131_T (0xa0a0a0a0a0a0a0a0,4,[5,3,1,4],false) :=
  mkSlice (w := 5) n131_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s12 : SliceProp true n131_R n131_T (0xaa55aa55aa55aa55,7,[5,0,1,2,4],false) :=
  mkEqSlice (src := 0) (dst := 3) n131_B n83_B n83_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s13 : SliceProp true n131_R n131_T (0x5500550055005500,6,[1,2,5,4],false) :=
  mkSlice (w := 8) n131_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s14 : SliceProp true n131_R n131_T (0x555500005555,4,[2,1,5,3],false) :=
  mkSlice (w := 0) n131_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s15 : SliceProp true n131_R n131_T (0xaaaa0000aaaa,4,[2,5,3,1],false) :=
  mkSlice (w := 1) n131_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s16 : SliceProp true n131_R n131_T (0x5555000055550000,5,[1,3,5,2],false) :=
  mkSlice (w := 16) n131_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s17 : SliceProp true n131_R n131_T (0x55555555,4,[1,3,4,2],false) :=
  mkSlice (w := 0) n131_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s18 : SliceProp true n131_R n131_T (0x1111111100000000,3,[4,3,2],true) :=
  mkSlice (w := 32) n131_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s19 : SliceProp true n131_R n131_T (0x303030303030303,7,[5,3,0,4],false) :=
  mkSlice (w := 0) n131_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s20 : SliceProp true n131_R n131_T (0xc0c00000c0c,4,[0,3,5],true) :=
  mkSlice (w := 2) n131_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s21 : SliceProp true n131_R n131_T (0xcc33cc33cc33cc33,9,[1,5,0,2,4],false) :=
  mkEqSlice (src := 1) (dst := 3) n131_B n105_B n105_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s22 : SliceProp true n131_R n131_T (0x33003300330033,4,[5,2,0,4],false) :=
  mkSlice (w := 0) n131_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s23 : SliceProp true n131_R n131_T (0xcc00cc,3,[4,0,2],true) :=
  mkSlice (w := 2) n131_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s24 : SliceProp true n131_R n131_T (0x3300330033003300,7,[5,0,2,4],false) :=
  mkSlice (w := 8) n131_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s25 : SliceProp true n131_R n131_T (0xcc00cc00cc00cc00,6,[4,2,0,5],true) :=
  mkSlice (w := 10) n131_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s26 : SliceProp true n131_R n131_T (0x333300003333,5,[5,2,0,3],false) :=
  mkSlice (w := 0) n131_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s27 : SliceProp true n131_R n131_T (0xcccc0000cccc,5,[0,3,5,2],true) :=
  mkSlice (w := 2) n131_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s28 : SliceProp true n131_R n131_T (0x3333000033330000,7,[3,5,0,2],false) :=
  mkSlice (w := 16) n131_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s29 : SliceProp true n131_R n131_T (0xcccc0000cccc0000,5,[2,0,3,5],true) :=
  mkSlice (w := 18) n131_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s30 : SliceProp true n131_R n131_T (0xcccccccc00000000,6,[4,2,0,3],true) :=
  mkSlice (w := 34) n131_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s31 : SliceProp true n131_R n131_T (0xf00ff00ff00ff00f,7,[5,2,0,1,4],false) :=
  mkEqSlice (src := 2) (dst := 3) n131_B n112_B n112_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s32 : SliceProp true n131_R n131_T (0xf000f000f000f00,5,[0,5,1,4],false) :=
  mkSlice (w := 8) n131_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s33 : SliceProp true n131_R n131_T (0xf000f000f000f000,4,[5,0,1,4],false) :=
  mkSlice (w := 12) n131_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s34 : SliceProp true n131_R n131_T (0xf0f00000f0f,6,[5,3,0,1],false) :=
  mkSlice (w := 0) n131_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s35 : SliceProp true n131_R n131_T (0xf0f00000f0f0000,7,[3,5,0,1],false) :=
  mkSlice (w := 16) n131_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s36 : SliceProp true n131_R n131_T (0xff000000ff00,6,[5,2,1,0],false) :=
  mkSlice (w := 8) n131_B n62_B n62_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s37 : SliceProp true n131_R n131_T (0x3300000033000000,4,[2,0,5],true) :=
  mkSlice (w := 24) n131_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s38 : SliceProp true n131_R n131_T (0xff00ff,4,[1,2,0,4],false) :=
  mkSlice (w := 0) n131_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s39 : SliceProp true n131_R n131_T (0xff00ff00,5,[1,2,0,4],false) :=
  mkSlice (w := 8) n131_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s40 : SliceProp true n131_R n131_T (0x33003300000000,3,[4,0,2],true) :=
  mkSlice (w := 32) n131_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s41 : SliceProp true n131_R n131_T (0x333300000000,4,[0,3,2],true) :=
  mkSlice (w := 32) n131_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_s42 : SliceProp true n131_R n131_T (0x3333000000000000,4,[2,0,3],true) :=
  mkSlice (w := 48) n131_B n19_B n19_L (by decide +kernel)
def n131_Z : List SliceD := [(0x5555555555555555,8,[1,5,3,2,4],false),(0xaaaaaaaaaaaaaaaa,5,[5,3,2,1,4],false),(0xcccccccccccccccc,7,[4,2,0,3,5],true),(0xf0f0f0f0f0f0f0f0,5,[5,0,3,1,4],false),(0xff00ff00ff00ff,5,[1,5,2,0,4],false),(0xffff0000ffff,7,[2,5,3,0,1],false),(0x3333333300000000,6,[4,2,0,3],true),(0x9999999999999999,10,[5,3,0,2,4],false),(0x1111111111111111,7,[5,3,2,4],false),(0x4444444444444444,4,[4,3,5,2],true),(0x505050505050505,5,[1,4,5,3],false),(0xa0a0a0a0a0a0a0a0,4,[5,3,1,4],false),(0xaa55aa55aa55aa55,7,[5,0,1,2,4],false),(0x5500550055005500,6,[1,2,5,4],false),(0x555500005555,4,[2,1,5,3],false),(0xaaaa0000aaaa,4,[2,5,3,1],false),(0x5555000055550000,5,[1,3,5,2],false),(0x55555555,4,[1,3,4,2],false),(0x1111111100000000,3,[4,3,2],true),(0x303030303030303,7,[5,3,0,4],false),(0xc0c00000c0c,4,[0,3,5],true),(0xcc33cc33cc33cc33,9,[1,5,0,2,4],false),(0x33003300330033,4,[5,2,0,4],false),(0xcc00cc,3,[4,0,2],true),(0x3300330033003300,7,[5,0,2,4],false),(0xcc00cc00cc00cc00,6,[4,2,0,5],true),(0x333300003333,5,[5,2,0,3],false),(0xcccc0000cccc,5,[0,3,5,2],true),(0x3333000033330000,7,[3,5,0,2],false),(0xcccc0000cccc0000,5,[2,0,3,5],true),(0xcccccccc00000000,6,[4,2,0,3],true),(0xf00ff00ff00ff00f,7,[5,2,0,1,4],false),(0xf000f000f000f00,5,[0,5,1,4],false),(0xf000f000f000f000,4,[5,0,1,4],false),(0xf0f00000f0f,6,[5,3,0,1],false),(0xf0f00000f0f0000,7,[3,5,0,1],false),(0xff000000ff00,6,[5,2,1,0],false),(0x3300000033000000,4,[2,0,5],true),(0xff00ff,4,[1,2,0,4],false),(0xff00ff00,5,[1,2,0,4],false),(0x33003300000000,3,[4,0,2],true),(0x333300000000,4,[0,3,2],true),(0x3333000000000000,4,[2,0,3],true)]
theorem n131_Z_ok : ∀ s ∈ n131_Z, SliceProp true n131_R n131_T s := by
  simp only [n131_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n131_s0
  · exact n131_s1
  · exact n131_s2
  · exact n131_s3
  · exact n131_s4
  · exact n131_s5
  · exact n131_s6
  · exact n131_s7
  · exact n131_s8
  · exact n131_s9
  · exact n131_s10
  · exact n131_s11
  · exact n131_s12
  · exact n131_s13
  · exact n131_s14
  · exact n131_s15
  · exact n131_s16
  · exact n131_s17
  · exact n131_s18
  · exact n131_s19
  · exact n131_s20
  · exact n131_s21
  · exact n131_s22
  · exact n131_s23
  · exact n131_s24
  · exact n131_s25
  · exact n131_s26
  · exact n131_s27
  · exact n131_s28
  · exact n131_s29
  · exact n131_s30
  · exact n131_s31
  · exact n131_s32
  · exact n131_s33
  · exact n131_s34
  · exact n131_s35
  · exact n131_s36
  · exact n131_s37
  · exact n131_s38
  · exact n131_s39
  · exact n131_s40
  · exact n131_s41
  · exact n131_s42
def n131_C : List (Nat × List (Nat × Nat × Nat)) := [(9,[]),(22,[]),(1,[]),(3,[]),(4,[]),(14,[]),(27,[]),(26,[]),(33,[]),(16,[]),(38,[]),(18,[]),(10,[]),(32,[]),(13,[]),(41,[]),(2,[]),(28,[]),(28,[(2,1,3)]),(7,[(1,2,3)]),(7,[(3,2,3)]),(5,[]),(6,[]),(7,[(2,0,2)]),(7,[(1,0,2)]),(7,[(0,1,3)]),(7,[(0,0,3)]),(7,[(2,0,3)]),(7,[(0,0,1)]),(7,[]),(19,[]),(28,[(1,2,3)]),(0,[]),(11,[]),(5,[(1,0,3)]),(15,[]),(39,[(1,1,2)]),(28,[(2,0,2),(1,2,3)]),(25,[(1,1,2)]),(10,[(1,0,2)]),(13,[(1,0,2)]),(32,[(1,1,2)]),(27,[(1,0,3)]),(13,[(2,0,2)]),(27,[(1,0,3),(0,1,2)]),(17,[]),(19,[(2,1,2),(0,0,1)]),(19,[(2,1,2)]),(5,[(1,0,3),(0,1,2)]),(35,[(2,0,2),(0,0,1)]),(8,[(0,0,1),(2,2,4)]),(34,[]),(30,[(1,1,2)]),(28,[(1,2,3),(2,1,2)]),(28,[(2,1,2),(1,2,3)]),(7,[(1,2,3),(2,0,2)]),(19,[(2,0,2)]),(35,[(2,1,2),(2,0,4)]),(19,[(2,0,2),(2,1,4)]),(6,[(1,1,2)]),(42,[(1,0,1)]),(21,[(1,2,3)]),(20,[]),(7,[(1,0,2),(3,2,3)]),(0,[(1,0,1)]),(7,[(1,2,3),(1,0,2)]),(2,[(1,1,2)]),(29,[(1,0,1)]),(23,[]),(16,[(1,0,2)]),(2,[(2,1,2)]),(28,[(2,1,3),(1,2,3)]),(4,[(1,0,1)]),(26,[(0,0,3)]),(9,[(0,1,2)]),(29,[]),(39,[]),(19,[(1,0,2)]),(10,[(2,0,2)]),(35,[(1,1,3),(3,2,4)]),(28,[(2,1,2),(3,3,4)]),(13,[(1,1,2),(1,0,2)]),(40,[]),(20,[(0,1,2)]),(19,[(0,0,1)]),(28,[(1,2,3),(0,0,1)]),(27,[(0,1,2)]),(29,[(0,2,3)]),(2,[(1,1,2),(0,3,4)]),(41,[(1,0,2)]),(27,[(2,1,2)]),(29,[(2,2,3)]),(19,[(0,1,2)]),(16,[(2,1,3)]),(28,[(1,2,3),(0,1,4)]),(13,[(0,1,2)]),(0,[(2,1,3)]),(0,[(1,1,3)]),(7,[(2,0,3),(1,2,5)]),(7,[(2,0,2),(1,3,5)]),(36,[(1,1,3)]),(13,[(1,1,2)]),(37,[(1,0,2)]),(34,[(0,0,1)]),(19,[(0,0,1),(1,2,4)]),(19,[(0,0,1),(2,2,4)]),(5,[(0,1,2)]),(37,[]),(5,[(3,1,2)]),(24,[]),(19,[(0,0,1),(3,2,4)]),(28,[(0,0,1),(3,2,4)]),(28,[(2,0,2)]),(25,[]),(36,[(1,0,2)]),(28,[(2,0,2),(0,0,1)]),(8,[]),(36,[]),(5,[(1,0,1)]),(12,[]),(5,[(1,0,1),(0,2,5)]),(13,[(3,1,2)]),(5,[(3,0,1)]),(2,[(0,3,4)]),(8,[(0,0,1)]),(13,[(2,2,3)]),(42,[]),(31,[]),(41,[(2,1,2)]),(26,[(3,1,3)]),(5,[(3,0,2)]),(30,[]),(35,[(1,1,2)]),(6,[(1,1,3)]),(42,[(1,0,2)]),(41,[(1,1,2)]),(19,[(1,0,2),(0,1,4)]),(28,[(2,1,2)]),(30,[(3,1,2)]),(28,[(2,1,2),(1,3,4)]),(34,[(2,0,2)]),(28,[(2,1,2),(2,0,4)]),(36,[(2,0,3)]),(28,[(2,0,3)]),(35,[(2,1,2)]),(21,[]),(25,[(3,1,2)]),(27,[(2,0,3)]),(25,[(2,1,2)]),(32,[(3,1,2)]),(28,[(2,0,3),(1,2,4)]),(0,[(2,2,3),(1,0,1)]),(31,[(1,0,3)]),(27,[(2,1,3)]),(19,[(2,0,1)]),(28,[(2,0,3),(0,0,1)]),(35,[(1,1,3)]),(6,[(2,1,2)]),(28,[(2,1,3),(1,2,4)]),(25,[(0,0,1)]),(13,[(1,0,2),(3,3,4)]),(2,[(0,3,4),(1,2,5)]),(28,[(0,0,1)]),(6,[(1,2,3)]),(28,[(0,0,1),(1,2,4)]),(28,[(0,0,1),(1,3,4)]),(25,[(1,2,3)]),(25,[(1,1,3)]),(2,[(0,3,4),(1,1,5)]),(2,[(2,3,4)]),(19,[(3,0,1)]),(0,[(2,0,1)]),(7,[(3,2,3),(2,1,5)]),(19,[(1,1,2)]),(19,[(1,1,2),(0,0,1)]),(7,[(0,0,1),(1,3,5)]),(28,[(0,0,1),(3,3,4)]),(28,[(2,0,3),(2,1,4)]),(36,[(0,0,1)]),(34,[(2,0,1)]),(0,[(2,2,3)]),(36,[(1,0,1)]),(35,[]),(24,[(1,0,2)]),(30,[(2,1,2)]),(0,[(2,1,3),(1,0,5)]),(28,[(2,1,3),(2,0,4)]),(36,[(2,0,1)]),(0,[(2,1,3),(2,4,5)]),(19,[(3,0,3)]),(5,[(2,1,2)]),(30,[(1,2,3)]),(7,[(0,0,1),(1,2,5)]),(30,[(1,1,3)]),(0,[(0,1,4)]),(13,[(0,2,3)]),(0,[(0,1,4),(1,0,5)]),(0,[(3,1,4)]),(13,[(3,2,3)])]
def n131_t : Tabs := (n131_C.map (mkCut true n131_Z),[],[[]],[2,6,7,10,14,15,18,24,26,32,34,36,37,38,39,41,43,44,45,46,47,48,50,57,59,61,63],[0,1,3,4,5,8,9,11,12,13,16,17,19,20,21,22,23,25,27,28,29,30,31,33,35,40,42,49,51,52,53,54,55,56,58,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_tp : TabsP true n131_R n131_T n131_t :=
  mkTabsP (cutsGood n131_Z_ok (by decide +kernel)) (by decide +kernel)
def n131_PM : List Nat := [4,64,0x80,0x400,0x4000,0x8000,0x40000,0x1000000,0x4000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def n131_QM : List Nat := [1,2,8,16,32,0x100,0x200,0x800,0x1000,0x2000,0x10000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x200000000,0x800000000,0x10000000000,0x40000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def n131_C16 := toC16 n131_t.cuts
def n131_K16 := toC16 (n131_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_cfg : DagCfg true n131_R n131_T n131_E n131_t 199 199 137438953471 27 37 137438953472 0x4000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001000000000800000000400000000200000000100000000080000000040000000020000000010000000008000000004000000002000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n131_PM n131_QM n131_C16 n131_K16 := mkDagCfg n131_B n131_tp (by decide +kernel)
def n131_d5_0 : List (List Nat) := [[w73,w177,w186,w202,w208,w214],[w73,w177,w186,w208,w211,w214],[w73,w155,w186,w205,w208,w214],[w12,w73,w155,w186,w208,w214],[w12,w73,w155,w198,w208,w212],[w102,w113,w186,w202,w208,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l5_0 : LevelN true n131_T 5 n131_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n131_cfg (LevelN_nil true n131_T 4) rfl rfl (by decide +kernel)
def n131_d5 : List (List Nat) := n131_d5_0
theorem n131_l5 : LevelN true n131_T 5 n131_d5 := n131_l5_0
def n131_x5 := toC16 n131_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len5 : 6 = n131_d5.length := by decide +kernel
def n131_d6_0 : List (List Nat) := [[w73,w155,w177,w186,w208,w212,w214],[w73,w155,w177,w186,w208,w214],[w73,w155,w177,w186,w198,w208,w212],[w73,w125,w177,w186,w202,w208,w212],[w73,w125,w155,w186,w205,w208,w212],[w12,w73,w125,w155,w186,w208,w212],[w17,w102,w155,w177,w186,w208,w214],[w17,w102,w155,w186,w208,w214],[w102,w177,w189,w202,w208,w212,w214],[w102,w155,w189,w205,w208,w212,w214],[w102,w177,w186,w189,w202,w208,w214],[w102,w155,w186,w189,w205,w208,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l6_0 : LevelN true n131_T 6 n131_d6_0 :=
  levelStep_fast (nl := 6) (nx := n131_x5) (hintWords 256 8 [0x2c2c282928282b27,0x26262ec82ec72d2d,0x28cb262b2626cac9,0x2829ca32cb0cc9c7,0x4848482848294829,0x4448484444484a49,0x510a510051444844,0x4829c9514848c7]) n131_cfg n131_l5 n131_len5 rfl (by decide +kernel)
def n131_d6_1 : List (List Nat) := [[w12,w102,w155,w186,w189,w208,w214],[w102,w177,w189,w198,w202,w208,w212],[w102,w155,w189,w198,w205,w208,w212],[w12,w102,w155,w189,w198,w208,w212],[w73,w155,w186,w195,w208,w214],[w73,w102,w155,w186,w202,w208,w214],[w102,w113,w155,w186,w208,w212,w214],[w102,w113,w155,w186,w208,w214],[w30,w102,w155,w186,w195,w208,w214],[w30,w102,w186,w202,w208,w214],[w102,w155,w186,w194,w208,w214],[w102,w155,w185,w186,w195,w208,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l6_1 : LevelN true n131_T 6 n131_d6_1 :=
  levelStep_fast (nl := 6) (nx := n131_x5) (hintWords 256 8 [0x42904ca24482929,0x482dc948484848cb,0x285148444444482d,0x48950b0b2dc9c748,0x2929292929292948,0x2929cc4a4a49490b,0x48cc484829949594,0x2948514848484848,0x4848444444485348,0xb6b6b56536b4949,0x4a4a4949562b566b,0xa1486b485656]) n131_cfg n131_l5 n131_len5 rfl (by decide +kernel)
def n131_d6_2 : List (List Nat) := [[w74,w102,w155,w189,w208,w212,w214],[w74,w102,w155,w186,w189,w208,w214],[w102,w113,w155,w186,w198,w208,w212],[w102,w113,w125,w186,w202,w208,w212],[w102,w155,w186,w194,w198,w208,w212],[w74,w102,w155,w189,w198,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l6_2 : LevelN true n131_T 6 n131_d6_2 :=
  levelStep_fast (nl := 6) (nx := n131_x5) (hintWords 256 8 [0xcc29514829290b27,0x2956]) n131_cfg n131_l5 n131_len5 rfl (by decide +kernel)
def n131_d6 : List (List Nat) := (n131_d6_0 ++ (n131_d6_1 ++ n131_d6_2))
theorem n131_l6 : LevelN true n131_T 6 n131_d6 := (LevelN_append n131_l6_0 (LevelN_append n131_l6_1 n131_l6_2))
def n131_x6 := toC16 n131_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len6 : 30 = n131_d6.length := by decide +kernel
def n131_d7_0 : List (List Nat) := [[w72,w125,w155,w177,w189,w208,w212],[w73,w155,w177,w189,w208,w212,w214],[w73,w125,w155,w177,w186,w208,w212],[w77,w133,w155,w177,w189,w208,w212],[w77,w125,w167,w177,w189,w208,w212],[w99,w125,w155,w177,w189,w208,w212],[w77,w155,w177,w189,w208,w212,w214],[w78,w155,w177,w189,w208,w212,w214],[w36,w102,w177,w189,w208,w212,w214],[w102,w155,w171,w189,w208,w212,w214],[w17,w102,w155,w177,w189,w208,w212,w214],[w17,w102,w155,w189,w208,w212,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_0 : LevelN true n131_T 7 n131_d7_0 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0x202210202020202,0x223020e020c0202,0x272321022124240e,0x2827282927272828,0x282628242a2a2727,0x2927262625252828,0x28c8c72826262927,0xd0e0e252b282628,0xc90e0e3030090c0e,0x2d2d262ec8c7262e,0xcc0ccb0c2e312eca,0x20202350208080c,0x2402160202020221,0x221362427022302,0x2020b0202022321,0x23020b0202022102,0x232102020b0b0b02,0x2020c0c0c0c0202,0xb0b24240c092323,0xe2402023a392121,0x270b0b27270b0b27,0x2427272a2a24240f,0x3b3b3c3c0b0b133b,0x363624240b270b27,0x2700002727000027,0x2727242a2a262606,0x3842274343000027,0xb0b060644444227,0x36423b2600270027,0x3e3e004236,0x3e451f453e062706,0x2a2a26263e462727,0x606444442423b3b,0x3b26002700270b0b,0xa00270042474742,0x27270a44440a27,0x450a0a0a44440a27,0xa0a0a0a0a070a,0x2829010148484400,0xa290acd270a2729,0xa070a450a0a0a28,0xa4400000a0a0a0a,0xce0a484444444427,0x101440a0a48]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_1 : List (List Nat) := [[w18,w102,w155,w177,w189,w208,w212,w214],[w102,w155,w176,w189,w208,w212,w214],[w19,w102,w155,w177,w189,w208,w212,w214],[w19,w102,w155,w189,w208,w212,w214],[w102,w155,w177,w186,w189,w208,w212,w214],[w102,w155,w177,w186,w189,w208,w214],[w1,w102,w155,w177,w189,w208,w214],[w102,w125,w155,w177,w178,w189,w208,w212],[w17,w102,w125,w155,w177,w186,w208,w212],[w17,w102,w125,w155,w186,w208,w212],[w102,w127,w155,w177,w189,w208,w212],[w102,w155,w177,w186,w189,w198,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_1 : LevelN true n131_T 7 n131_d7_1 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0xa274e3e1f0b0b4d,0x2a26272700270027,0x270000270627272a,0x4545070a27290a27,0x2642270a0b0b0a07,0x3e1f00003e424e3b,0xa0000463e272727,0x454b454f070a2929,0x270a0b0b0a06073e,0x2627272a2a262627,0xc72427425050423b,0xa27d00a27cf2428,0x282b0a52520a0a28,0x282929292d292d3b,0x5328c82828282824,0x542854d12d2d2628,0x48d3d24826265555,0xce48cd2928292848,0x2644442656575756,0x58582853262b283b,0x283b4c484c482824,0x2929290b290b281f,0xb0b3b2859592828,0x482929483b3b3c3c,0x3b0b0b3b5a5b5b5a,0xa1f42020209283b,0xd0e0d0202020b02,0x10d040c04cd0c0c,0x4040c04040e0404,0x5d0404040a044904,0x40101ce0a010404,0x202020302080404,0x2702270223020802,0x302034e27000202,0x2302230208020823,0xc924280227020a02,0x42804d6d5043ed4,0x282b]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_2 : List (List Nat) := [[w102,w125,w177,w186,w189,w202,w208,w212],[w102,w125,w177,w189,w202,w208,w212],[w102,w125,w155,w186,w189,w205,w208,w212],[w102,w125,w155,w189,w205,w208,w212],[w12,w102,w125,w155,w186,w189,w208,w212],[w103,w125,w155,w177,w189,w208,w212],[w102,w125,w155,w165,w189,w208,w212],[w73,w102,w155,w186,w208,w212,w214],[w73,w102,w155,w186,w208,w214],[w73,w102,w125,w155,w188,w208,w212],[w73,w125,w155,w186,w195,w208,w212],[w73,w102,w155,w186,w198,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_2 : LevelN true n131_T 7 n131_d7_2 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0x304d154d4ca2165,0x210803210c0404,0xcf21652165030303,0x303090303030454,0x9030867030a6603,0xd0cd268d5cb0265,0x102650202020804,0x3020368d0000202,0x2302050802020423,0xd020d020b020a02,0x2d369d6cc240c04,0x2020c0202020221,0x242402090223020e,0xb02020423210221,0x203020002020e24,0x2024c4c00030301,0x304030a6e030304,0x30a030903050308,0xa0a0a282d0a030b,0xa0a48560a000a0f,0xc70a0b0a0f0a480f,0x52520a0a000a002d,0xa0a52520a44440a,0xa52520a2b440a0a,0x2828482828280101,0xf4828484828ce48,0x4856284828564848,0xc8282d4456485644,0x282dd72d4828282d,0x44282d282d282d48,0x2e482ed848712844,0x4871444471727373,0x4471712b44724873,0x303040121047344,0xa78040403090404,0xa04000404212104,0x4040404040a0401,0x101d70a01040404,0x2d040a042d042dcb,0x104042804040428,0xc904040a04560404,0x40104040004042d,0x101280a010a]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_3 : List (List Nat) := [[w73,w102,w125,w155,w186,w202,w208,w212],[w30,w102,w125,w155,w187,w208,w212],[w102,w125,w148,w155,w189,w208,w212],[w35,w102,w125,w153,w155,w189,w212],[w102,w125,w155,w187,w189,w203,w208,w212],[w102,w125,w155,w189,w203,w208,w212],[w102,w133,w155,w167,w189,w208,w212],[w102,w155,w167,w189,w208,w212,w214],[w102,w125,w155,w163,w189,w208,w212],[w30,w99,w102,w125,w155,w208,w212],[w102,w155,w168,w189,w208,w212,w214],[w19,w78,w102,w155,w189,w208,w212,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_3 : LevelN true n131_T 7 n131_d7_3 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0xd82dcbca040e6504,0x404210404010202,0x4040a230404020c,0x404210404010a21,0x402000204080481,0x20304010a040100,0x405040804030308,0x308040303080408,0x306060303210321,0x303090f03070703,0x2d032d0308030803,0x3232d2d212d2103,0x2210c0403042d03,0x3030102030200,0x8603030303048585,0x305088708020304,0x202030b030a0309,0x210b212102000200,0x2020b0b0021000b,0x21232128210a210a,0xb0b000b210a2145,0xa0a0b0b0b000b00,0xa290b0a0b0b0a0a,0xb0b0a0b450b07,0xb0b0b4c0b00000b,0x401000402000204,0x30302080304010a,0x804050408040303,0x204020c04040804,0x421040a04210402,0x210a048104210404,0x10a21,0x2700429300920000,0x70029000a000000,0xb000a004500,0xb92000000002800,0x64b4627000b8b00,39]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_4 : List (List Nat) := [[w102,w113,w155,w189,w208,w212,w214],[w30,w102,w155,w186,w208,w212,w214],[w30,w102,w155,w186,w208,w214],[w102,w114,w155,w189,w208,w212,w214],[w102,w154,w155,w189,w212,w214],[w102,w152,w155,w189,w212,w214],[w102,w155,w189,w194,w208,w212,w214],[w14,w102,w155,w189,w208,w212],[w102,w155,w185,w186,w208,w214],[w102,w155,w189,w195,w208,w212,w214],[w102,w155,w189,w202,w208,w212,w214],[w102,w155,w186,w189,w195,w208,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_4 : LevelN true n131_T 7 n131_d7_4 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0xa270a2729290a0a,0x293e0a2927292900,0x29074545070a0027,0x940a0f0b290b4c0a,0xdad9299429290000,0xad9969529942929,0xa0a0a0f0a0a280a,0xf0a480f0a0a4856,0x52520a270a0a0b0a,0x52520a0a270a0a0a,0xa0a0a990a44440a,0x1010a52520a9a44,0x282929ce48da2948,0x48480f4816484828,0x5644485629482956,0x4829285429445648,0x2853289b284828db,0x5429dc5448714444,0x44712953299b2948,0x4453489b48717144,0xa0a9b444471716d,0x9d2d0a2d0a2d2d4d,0xa2d290a272d0b00,0xb4c0a2d07454507,0x2d9d00002d0a002d,0x2d070606079e2d4c,0xa0a2d4c0a3e2d3e,0x7064444060a2d2d,0xa0a07060a060706,0xa064444070a0706,0x60a0f0f0a0a4c4c,0xf0a0a4c0a064444,0x70744440a440a0a,0x3e3e3e3e07060607,0xf0f0f0f9f9f9f9f,0x607060706060606,0x607060706070607,0x9f9f060607060607,0x6060f0f0f0f9f9f,0xf0f0f0f9f0f0606,0xa07070706060606,0x276b2707070a0a0a,0x28000a290a6b063e,0x450706060f0fdd0f,0x60a0b0b0a0700,0x4406070706060600,0x440a440644064406,0x440a440644070a44,0x3ea03ea00a074406,0x70606070aa0a00a,0xa06ba00a0a52520a,0x520a070606073e0a,0x6b0a070a060a0a52,0xa52520a0a0f0a0a,0x56dd564853285328,0x56494828de485648,0x5648564444564956,0x4853534856485653,0x445649a256565649,0x485648a248485644,0x7b56564448565649,0x48a2564856445648,0x445649566b445649,0x2d0a0a0a0a565644,0xd02da32d0a2d280a,0x282d000a290a2d27,0xb280a2d07454507,0x2d6b00002d0a002d,0x51df00d00054cfa4,0x2986860a0a0a0a51,0xa290a85850a290a,0x4545074c4c878727,0xa0b290b280a4c07,0xa5a5854c6b000085,0x2d2d48482d28482d,0xdb28a62d4848d748,0x2d2d282d2d29d22d,0x2d48282d2948a62d,0x5756a1a128de2d0f,0x6b44442d5657]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_5 : List (List Nat) := [[w102,w155,w186,w189,w202,w208,w214],[w102,w113,w125,w155,w186,w208,w212],[w102,w112,w125,w155,w189,w208,w212],[w102,w125,w155,w179,w189,w208,w212],[w30,w102,w125,w155,w186,w195,w208,w212],[w30,w102,w155,w186,w198,w208,w212],[w30,w102,w125,w186,w202,w208,w212],[w98,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w189,w196,w208,w212],[w102,w114,w125,w154,w155,w189,w212],[w102,w110,w125,w155,w189,w208,w212],[w102,w128,w154,w155,w189,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_5 : LevelN true n131_T 7 n131_d7_5 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0xd22dd84c515154d1,0x4c4848294829e02d,0xa7a5a54848dc4854,0x4c534c29294c4ca7,0xf8548284c2948a7,0x575756a8a84c5329,0xd04046b4444a756,0xd0d0d44445d5d0d,0xe10b0b49490b0d0d,0xde294aedad994ae,0x204030202020d0d,0x20002000201020a,0x205020002040203,0x2d2d0200020a0223,0x20201020a0202,0x204030202215252,0x20a022302050208,0x5ddb04040da30200,0x4160404280404e1,0x40a045604040104,0x404290404280404,0x710a010a04990401,0x404040404e20101,0xa01040465040404,0x4b5040d040101dc,0x400040002020408,0x402020903030401,0x80a040a04050409,0x40421010a020208,0x1020a020202040a,0x20221a3a3000202,0x2302050002020403,0x210303020b020a02,0x442107210a030323,0x303212123210521,0x5210a2108210a21,0x8020002042d2d21,0x401040004020208,0x409040202090303,0xa04010a040a0405,0x6040a2304042101,0x2121062106214421,0xa2108210a210303,0x644064406212d21,0xa0a08080a440303,0x303060a07440644,0x6060a0a08080a06,0xf030a030803080a,0x80a080a03]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7_6 : List (List Nat) := [[w102,w125,w155,w186,w194,w208,w212],[w102,w125,w155,w185,w186,w195,w208,w212],[w102,w155,w185,w186,w198,w208,w212],[w31,w102,w125,w155,w189,w208,w212],[w102,w155,w189,w198,w202,w208,w212],[w74,w102,w125,w155,w186,w189,w208,w212],[w74,w102,w125,w155,w189,w208,w212],[w23,w102,w125,w155,w189,w208,w212],[w68,w102,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l7_6 : LevelN true n131_T 7 n131_d7_6 :=
  levelStep_fast (nl := 30) (nx := n131_x6) (hintWords 256 8 [0x44440fe349490404,0x6a676b560fdd0f56,0x49be0e6a6b0b6b6b,0x6ba4debf040b0b49,0x453045304e3a304,0x404044b0404a256,0xa04560404047b01,0x456040104040416,0x101560a010a0404,0x600030300020203,0x803020207010303,0x303090903030403,0x2020a030b030705,0x3232d2d212d2108,0x404e400d50054d4,0xa0aa5a504040101,0x14c5329042904,0x64b4b06a54c0001,0x4020d020a52520a,0x2e06ee46502040d,0x203020102000202,0x402020c08020200,0xa020b0205022302,0x20323216edf0302,0x202010300030002,0x503090304030803,0x210802020a030b03,0x20202080b0b0b,0x202000203020102,0x223020402020c08,0x4c03020a020b0205,0x794c4c]) n131_cfg n131_l6 n131_len6 rfl (by decide +kernel)
def n131_d7 : List (List Nat) := ((n131_d7_0 ++ (n131_d7_1 ++ n131_d7_2)) ++ ((n131_d7_3 ++ n131_d7_4) ++ (n131_d7_5 ++ n131_d7_6)))
theorem n131_l7 : LevelN true n131_T 7 n131_d7 := (LevelN_append (LevelN_append n131_l7_0 (LevelN_append n131_l7_1 n131_l7_2)) (LevelN_append (LevelN_append n131_l7_3 n131_l7_4) (LevelN_append n131_l7_5 n131_l7_6)))
def n131_x7 := toC16 n131_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len7 : 81 = n131_d7.length := by decide +kernel
def n131_d8_0 : List (List Nat) := [[w73,w125,w155,w177,w189,w208,w212],[w77,w125,w155,w177,w189,w208,w212],[w102,w155,w177,w189,w208,w212,w214],[w102,w125,w155,w171,w189,w208,w212],[w17,w102,w125,w155,w177,w189,w208,w212],[w17,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w175,w189,w208,w212],[w102,w125,w155,w177,w189,w208,w212,w216],[w18,w102,w125,w155,w177,w189,w208,w212],[w18,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w177,w186,w189,w208,w212],[w1,w102,w125,w155,w177,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_0 : LevelN true n131_T 8 n131_d8_0 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 256 8 [0xe210c020e020e02,0xd020c020c0e2102,0xc0c0c0e0c0e0202,0xc702222302232202,0xc21210c0e0e020e,0xe08080e0c02020c,0x25c8262523252523,0x821080e0e21262f,0xc21250c25212321,0x80d020c08210c21,0xc02230223020d0c,0xe230e0823020c02,0x2325230e080e08c9,0x2373502ca340225,0x20c382102cb210c,0x160c1602020f020c,0x2202cc24020ec702,0xc0c0c0c22230223,0x360c02020c0c2121,0x3623363623340e0e,0xe0e21243836cd3b,0xc362123210c210c,0x20c210c210c2136,0xc0c02230223020c,0xe23020f0c0c0f02,0x36230e240e242336,0x2728273e28273623,0x272840273e3f273e,0x3e3e271f3e27c828,0x4127cd40273b4027,0x27282827ce402742,0x1f271f1f271e2728,0x421e271e273b273e,0x272828d027cf3e27,0x274b1f0627d2d128,0x270f3b4c27063e4b,0x270642d4274cd30f,0xd7281f283ed6d506,0x42422628d93b28d8,0x42423e1f3b1f3e28,0x14444011f1f1f1f,0xc0809040c08080c,0x80c08040c040908,0x520a0c0c0c0c0c04,0x704440108010a52,0x104060407010601,0x4401440144010401,0xc080c040a5c01d0,0x80c080409040c08,0x80a080c080c0c04,0x807040e0c040852,0x80c040708090409,0x408044c080c040f,0x52520a0804080408,0x1f0242020d02020a,0x8020d02020e0302,0xda023b0223022302,0x802020202020302,0x1020c022302020c,0x302032fd1440202,0xc0802020c040223,0x252020a02230223,0x107020d0d0208db,0xe0e030701060206,0x2092307020c0c04,0x20f0a4c02072309,0x21024402014c0a0f,0xc08020c04020302,0x52020a0223022302,0x101044403030102,0xd244012301442304,0x23030803040a2f01,0x40352030a030c03,0x80408dc04230408,0x44442d0a2352230e,0x2d090a0c2d0c2d0c,0x2d0c0a0c0a092d0c,0xc2d0a0c2d0c2d0a,0xa440c440c0c0a2d,0xc0744100c064407,0x5e0a44440a060a11,0x4c444c440a445e44,0xa0c0c0c0c0c0a0a,0xc0c0c0a0c0c0a09,0xa0c0a0c0c0c0a0c,0xa4c0a0c0a0d0a0c,0xa070c090a090c07,0xa0a5f0a5f0a4c0c,0x3020a4c5e0a0a0a,0x223020802020202,0x2020b380202020c,0x34202021f3b3b0c,0x208600203230302,0xc02022302230208,0x4c0202020c0b020c,0x2302022308020208,0x4202024d0202020c,0x6103021f1f0202dd,0x2080208020f0202,0x2332302021f2302,0x80202020203020c,0x2020c020c022302,0x82303020338d344,0x202230223020802,0x4c020c0c02020c0a,0x210064c44070262,0x634c0311074c4406,0x4c080d020d084c02,0x90211094c230702,0x2d0c0c0a15074c23,0xa02030221024402,0xa02230223020802,0xa4403030c022d02,0xa235044230a0808,0x803080a4c444c44,0xc030a030c032303,0xa080a230a082303,0x2d0d2d0a23502308,0x9020c0e090d0d0d,0xc90e0e0e0ec72402,0x44014401240e640e,0x421f541f3dde421f,0x2d2654d8d726340e,0xc540ce0df030c2d,0xc040c5555540e03,0x4020ce30ce2e102,0x4db0d0e0d0e044c,0x52520a6a6b6b6adc,0x8230909230e3b0a,0x9083b0e080e6708,0x1f0c090e02e40224,0x40c03030c1f4242,0xf02044c024c0c0c,0x909230e3b0c0c4c,0xd0d0b0d0b080823,0x1240e59590e0e0d,0x3b3bd93b3b440144,0x40d0d043c3c0b0b,0xa0b0b0a6c6b6b6c,0xe08083b]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8_1 : List (List Nat) := [[w72,w102,w125,w155,w189,w208,w212],[w73,w102,w155,w189,w208,w212,w214],[w73,w102,w125,w155,w189,w208,w212,w215],[w34,w73,w102,w125,w155,w189,w208,w212],[w73,w102,w125,w155,w186,w208,w212],[w102,w105,w125,w155,w189,w208,w212],[w76,w102,w155,w189,w208,w212,w214],[w30,w102,w125,w155,w189,w208,w212,w213],[w35,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w187,w189,w208,w212],[w77,w102,w133,w155,w189,w208,w212],[w77,w102,w125,w155,w167,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_1 : LevelN true n131_T 8 n131_d8_1 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 256 8 [0x64c0107020e4c02,0x211074c01060210,0x40c214c02e5210c,0x902092307020e4c,0x4402010e0e0a0723,0x4020e21c7022102,0xa02230223022d02,0x444212101025202,0x123014423040101,0xe21040a4c014c44,0x52210a216f212304,0x40a0423040e0421,0x2828280a2352230a,0x2828d20a28283e0a,0xa4b28060a28280a,0xa0f0a4c0a06284b,0xa0644710a280a0f,0x2828c82828284406,0x2828282828280a28,0xa52520a28282828,0x280a712844442828,0x520a7270702f0a28,0x280a714444710a52,0xa0ae7e6280a280a,0x440a44710a280a28,0x4444710a52520a28,0x52212121702b4470,0xb21210303210b21,0x52210b2176216521,0x3020f0321772102,0x212121210e21210f,0x5252022102210821,0x21210a2144212101,0x21e8210452522121,0x92121230e215204,0xe21214c02032152,0x2217702210e2103,0x2121714421212102,0x4210a0421217001,0x7523212170092121,0x4421442121210a21,0x79210a2121030321,0x21210a210a217a21,0x21210a0a08212121,0x40e0e0e0a0a0a21,0xe0e04017b047b01,0xe0e0e04040edc04,0x40e6a0409040f04,0xf040f0e0a046a0e,0xe2d014444010e0a,0xe92d09040e0e2dc9,0xe2d0e2d040e092d,0x440144010a52520a,0x4401047c01ea0104,0x1e7e67144014401,0x2e042eeb04710a7c,0x40a52520a757373,0x520a0e0e0a750473,0x9090909090a0a52,0x90909444409090a,0xa09090a09090933,0x909090a09090909,0x10060944090a090a,0x90a11070944090a,0x90a0c09090a0f09,0x90a0f0a090a0d0a,0x90a0909090a0909,0x44440a4407440707,0xf440a440944090a,0x90a7d7d0a0a0f44,0xa0f0f0f0a090909,0xa0a0a090a090a4c,0x450a090909090a0a,0x6073e4506074b06,0x607284506073e45,0x4506070606457245,0x4506070f4506070f,0x3e3e450645060706,0x45284528453e3e45,0xf45062845064506,0x606450606450f45,0x454506073e28283e,0x6060f0f0f0f0711,0x720f074545070606,0x60606060f0f0f0f,0x745060745074507,0x202210707070645,0x2121210b21522121,0x210b212321092152,0x30d02217f210352,0x2121210d21210f02,0x15252212121210a,0x2152212121442121,0x452528052032103,0x820d21080421ec21,0x21090321526b2121,0x16070309214c0362,0x7160f0603100683,0xd087f030f0f0311,0x847e0703ed080d03,0x1507ee0f09031109,0xc2d09030f2d1203,0x3600321212d212d,0x212d2108212d4d21,0x16212d21162d212d,0x1608080f0c03030c,0xf160f2d0f0f0f0f,0xf0c030803082d16,0xc0f032d0f030c03,0x82d087e080f030f,0x44012d0f0f2d080f,0x9040e2d0e2d0144,0xe040e04092d0e2d,0xf2d0e2d0e042d0e,0x440144010a52520a,0x604070106010704,0x44011604010e0104,0xa16011644014401,0x7f040c88f0ef0c04,0x7e0fec040e0e0e04,0xf040a52520a0f7e,0xf0904097e07040f,0xa09040f0a0e0407,0x40f0f040e0f040d,0x52520a0a0f040f0a,0x1189890b164c020a,0x3e214c02f1214c02,0x4c0a2802280a4c02,0x6234b024b230602,0x21020b020b28280a,0xb020a024021ca02,0x2280a0223022302,0xb2121834c280b4c,0x23890b230a440b0a,0x210a0a890b4c0b0a,0x210a218921232128,0xa0a230a2823210b,0x21210a230b230a0a,0x630b2121f10b2121,0x21214c03024c2102,0xb210b2108210c21,0x21cb21020b210b21,0xe21210f21022102,0x21210b0b21212102,0xa210a02020b0b0b,0xa21092123210e21,0x210b21]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8_2 : List (List Nat) := [[w102,w125,w155,w167,w189,w208,w212],[w99,w102,w125,w155,w189,w208,w212],[w77,w101,w102,w125,w155,w189,w208,w212],[w77,w102,w155,w189,w208,w212,w214],[w30,w77,w102,w125,w155,w189,w208,w212],[w77,w102,w125,w155,w185,w189,w208,w212],[w78,w102,w155,w189,w208,w212,w214],[w30,w102,w155,w189,w208,w212,w214],[w34,w102,w155,w189,w208,w212,w214],[w36,w102,w155,w189,w208,w212,w214],[w102,w155,w185,w189,w208,w212,w214],[w102,w155,w186,w189,w208,w212,w214]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_2 : LevelN true n131_T 8 n131_d8_2 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 512 7 [0x18406211082c420b,0x3c0609108e04203,0x20420b0b0841203,0x841621058841621,0x2c18030182c420b,0x181607018180607,0x2d160b45020100b,0x2c700b7902c168b,0xc1003041309803,0xc980c01830060c,0x3406f304130060b,0xc0e8c3f80c1a08,0x381607018251609,0x23012030602c1e03,0x201608260211608,0x2c12044582c164c,0x1c08090583c080e,0x100e01030100c01,0x30987f02130980c,0x251a07020389804,0x281204039301204,0x2c020e0503c080d,0x3816cc0702c020b,0x38080b07038080e,0x2c160a0702c1c0b,0x4084400910020a,0x48801220040801,0x38080a26004980b,0x2351a3a7a0101c0e,0x38080a0582c148e,0x28080a260101c04,0x8c460a0582c140e,0x1816231188c4609,0x8c16230382c4623,0x14040b1182c460b,0x140a89118084607,0x8c1623118080423,0x38460c10884460b,0x8c1623010081423,0x8c0a020102c460a,0x8d12230582c1605,0x2c980a0783c160a,0x130143e0593014f2,0x28980a14028500a,0x18164b0512c1606,0x742c4c058a0500a,0x28704005b34800b,0x3c167e058281628,0x3c500b0782c500a,0xa0500a0582c160b,0x2c140f3f1f81e0a,0x282c0b05858140b,0x28144c0503c1428,0x28880a05828144c,0x3c160b07828160b,0x84980201a25120b,0x8427f1080c1a21,0x110422101008420d,0x841421108841621,0x28420a1088c4209,0x84e244108844221,0x84060310a3c0221,0x104221068204204,0x284282109ac42f4,0x844221108844221,0x28422110828140a,0x8c4623050281c0a,0x1c0223118188823,0x1c08020688d1823,0x8cd623011ac4623,0x140823050100e04,0x384605028144623,0x1446050108c0423,0x8c168311910460a,0x304223050284689,0x284689118281c21,0x2814230508c4623,0x18000a0508c4623,0x359ecf5000f87c06,0xa05000389c47c00,0x12c0006031c40028,0x980b03000964b,0xa000280003c160f,0xf88000671000010,0xe228000a0e200,0x2c0006030009606,0x50000583c000f,0xa05071030400006,0x2c2c062592c0c71,0x4000001c0402c0b,0x1c42c062592c0c10,0x1014058160b,0xc4b0582c0c10,0x41120b448180010,0xa5a40a7b8a4500a,0x1c47c0a140a05228,0xa4960a258a40c0a,0x3c140f051301406,0x280c4438828980a,0xa4501e149c48806,0xa01471148a52e0a,0x28a452050f8508f,0xa47c0a389108828,0xa51e29142605228,0x1c4520a29148143e,0xa47c0a389c48844,0x3e5f071051c4520a,0x1c41471051c4140a,0x148a40a389101444,0x23c888f22110e20a,0x13014fa168a0148f,0x130140f0783c502d,0x28980a14028500a,0x12c141125930fc06,0x130980a7d818980f,0xb43c2d0f0589844,0x1f85a0a16930143e,0x585a2d260281e2d,0x1301416221105a0a,0x281e7e3f03c144c,0x581e160783c1e4c,0x3c147e050588844,0x28144c05028980a,0x3c1e4c051101444,0x1101e442203c1416,0xf87c3e140f82412,0x1c40c06030a07cd6,0x1c4e228388a0e271,0x12c224b1f12c0c06,0x1302cfc030f80c4b,0x4098160783c1e0f,0xf87ccf1f0f8203e,0x12c0c71389c4e23e,0x402c0f078580c4b,0x1c4e271388400c06,0x18964b03018e271,0x581e0f0783c2c06,0x182006030187c10,0x3ce2160312c9606,0x400c06080582c0f,0x400c06258189606,0xa02012080480c06,0x3f40c06050f8503e,0xa0500a030285006,0x1481407030180e0a,0x280c44220181452,0x18143e030f80c06,0x1c7c0a141c4500a,0x1481407088180c06,0x280c44220181452,0x1814060301c9606,0x281e0a030281e0a,0x181410030188806,0x1850067f0180c44,0x3ce20a0301c0c0a,0x281e0a0782814ff,0x1481406220288806,0x1888440301c1452,0xb5ae2d0381c8806,0xa05b00168a01454,0x285a4c14028980a,0xa0140f169f85ae6,0xb4980a141482c52,0x404984c050588844,0x130500a260287c4c,0x3cfc7e07be01428,0x282c520b148980a,0x3c1416221102c4c,0x12c144b3f018140f,0x1308828140280c0f,0x3c142807828da16,0x1301416078a0140f,0x1ec880a140282c0f,0x288a44c05110f60a,0x110880f510282c52,0x51288880f]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8_3 : List (List Nat) := [[w102,w155,w186,w189,w208,w214],[w1,w102,w155,w189,w208,w214],[w102,w155,w189,w206,w208,w212,w214],[w102,w155,w189,w207,w208,w212,w214],[w102,w113,w125,w155,w189,w208,w212],[w29,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w158,w189,w208,w212],[w30,w102,w125,w155,w186,w208,w212],[w79,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w188,w189,w208,w212],[w34,w102,w114,w125,w155,w189,w208,w212],[w102,w114,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_3 : LevelN true n131_T 8 n131_d8_3 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 512 7 [0xa204282a0a1b028,0x39c5028388a0504c,0x1ecf628390a14428,0xa0e24c2a40c9871,0x28944547c9c45071,0x5898713d9ece272,0x1b4e272512889816,0x1c450a2143fce271,0x1c4507b3d9ecf671,0xa01e4c07a88f67b,0x1c42c4c2603c980f,0x2a4220f0783c1e0f,0x2a850d9140441ea9,0xa0fc0f140a05028,0xa0e21654aa4500f,0x581e7e3f03ce228,0x3cfc280785952a9,0x3c2c2854aa42c16,0xf85a3e1683d52a9,0x180c0a050b4980a,0x180e06050a00c7e,0x18142d168280e06,0x28984c050188844,0x28fc063f0180c0a,0x3c1407030180e06,0x1108806260281e0f,0x1f81428050181406,0x280e0a030280c0a,0x110140a07828144c,0x1814060301c880a,0x180c1103018884b,0x1100e06050180e0f,0xf87c07039100c44,0x1ce271389c47c3e,0x180e4b0312c0c06,0x3c0c070312c0c07,0x180c060303c1e0f,0x180c07389c4e271,0x180e060392c0c4b,0x3c1e0f0301c0c4b,0x180e06030180c0f,0x1c0c07258189606,0x1c41e07258180c06,0x180c060783c1e0f,0x180c07030180e06,0x180c4b030180e4b,0x180c07258180e06,0x180c06038180c06,0x301a0e0101c0e07,0x841a02108081802,0x30040d06030040d,0x8460211834040c,0x80e0d01030040c,0x244207010181a06,0x341802068841a02,0x30180d012b01a0d,0x240407118300409,0x8980d038081223,0x84180d0103c1a0d,0x8c1a0d068341821,0x259ee944b08d2c96,0x8c420c1083128ad,0x841821060841821,0x36080d118341a23,0x2584696118341a0d,0x849803828841203,0x400c4c0081c0609,0xc2207260040c03,0x1c064c260115e4c,0x13012030882498b0,0x41a0d050540e4c,0x840603108848821,0xb4422d020204204,0xc0221290841421,0x40801008108803,0x49844009100244,0x34060801810144c,0xca4030500c1a03,0x10980802020ce04,0x28a452050200808,0xb41a2d291108852,0x24a50629024140d,0xb4142d068281a0a,0x28a452052c85ab1,0x1100e0a221488852,0x441a07220401a06,0x1481444220280c0a,0x110984405110a444,0x1481a5206028144c,0x281a0d05034140c,0x34a40a068341a0d,0x34140c050341452,0x1480e0a068281a0a,0x341407290241409,0x341a0a06acc144c,0x28140d050281a0a,0x12080d02028a452,0x1ec087b008101adc,0x340804070381a01,0x101804078102c16,0x28086a068101a6a,0x41a0a078101e0d,0x341c54068048844,0x38080c0741c1804,0x28a452051d41c9b,0x4200204220048801,0x110024400810a801,0x15002f97c1c48801,0x36125406010e20a,0x1501a9b06810a80c,0x26d040405148a40a,0x281a0d05208ea04,0x81e0f01028a452,0x1c1606010181607,0x849802318841802,0x34040d059dc0409,0x812230380a140b,0x3c160e0101c4609,0x2c040b0482c1802,0x870211c0084202,0x8c04230102c040b,0x81e0b078081602,0x2cca0b06084420b,0x2c16230583c4616,0x30420c058581616,0x841821060844621,0x58467e3288c420b,0x3c460b11994160b,0x20100d009108801,0x24110b04024080d,0x1010b704010ee04,0x148140f329f81ee8,0x108801040041452,0x180807008180207,0x42c04008580204,0x42c44009100244,0x215e08060101416,0x20a80802130080c,0x28100d04034fe04,0x101e0f02020a408,0x1c1009020241007,0x201804078201c04,0x3c10040403c080d,0x28100f0203c1004,0xc982101828a452,0x841221108849802,0x1353c21109897021,0x8498213c8844221,0x430462110a113c21,0x2806030180c5a21,0xc4221220845a21,0xb44208108284203,0x845a21050845a21,0x85a21108845a2d,0x84042d010b4984c,0x85a02268849a02,0xb404230108c042d,0x1c5a4c010b4044c,0x840e02030b40c02,0x3004161083c0409,0x81a2d0680a1a2d,0x2446090101c4677,0xb41e02260b40e02,0x304221060300409,0x2793c235c1e4f29e,0xb49a9e7d2745a23,0x30422310830420c,0x1e44621060845a21,0x8c5a4c3c8b4469e,0xb4469e]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8_4 : List (List Nat) := [[w34,w102,w128,w155,w189,w208,w212],[w102,w128,w155,w189,w208,w212],[w102,w125,w149,w155,w189,w208,w212],[w34,w102,w125,w154,w155,w189,w212],[w102,w125,w154,w155,w189,w212],[w102,w125,w155,w189,w194,w208,w212],[w13,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w185,w186,w208,w212],[w102,w125,w155,w186,w189,w195,w208,w212],[w102,w125,w155,w189,w195,w208,w212],[w102,w155,w186,w189,w198,w208,w212],[w102,w125,w155,w186,w189,w202,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_4 : LevelN true n131_T 8 n131_d8_4 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 512 7 [0x849803310849803,0x13006110904888b9,0x130064c041300616,0x12c98120300c9808,0x4380c4c2612c069c,0x84882116930980a,0x20420a1080c0621,0x841421168845a21,0x28880301848422d,0x1102444418281008,0x20141222130880a,0xc24031f00c1003,0x131064c2600c980a,0x28100a04028100a,0x18200a260481408,0x1c47c1e0f0f82006,0x18964b031c4984c,0x400c10260582c4c,0x180c06080182006,0x442010030400c06,0x12c0c7126130e206,0x1898160b1300c4b,0x130984c26018964b,0x1108801258189606,0x24104c040240801,0x101a0804034ee04,0x2ecf2ba3c8101008,0x40e0405148a40a,0x2002060201c0206,0x40801008108801,0x49844009100244,0x10980806010144c,0x10984c02030100f,0x1c1009020241007,0x201e04068201804,0x1fc080826020084c,0x148100a04034100d,0x1300808020200808,0x148a40a260200808,0x130070c10930060a,0x1898440380d7821,0x2f40e4c22018070e,0x3c1e03088482412,0x209803260209803,0x110422d26130144c,0xc4221168845a21,0x284208108284203,0x1101e443d0845a21,0x20100a2200c060f,0x28984426110140a,0x20100a0900c067a,0xc100a3d03c140a,0x3c1e03260280608,0x1c100a040281e3e,0x1c2a150381c0c06,0x13098bc1f2f57a3e,0x1c0e4c0783c9875,0x1c0c070301c0e07,0x1df606038180e06,0x1c2a070a81c0cbd,0x540e15038540e15,0x3c1e4c5e930983e,0x80a4c0783c984c,0x140421010840405,0x1c040e01014040e,0x1c04050101c0a07,0x844207010140405,0x1c0a06038180e06,0x140c05038080c02,0x1dfa06038141209,0x84420e108380c6b,0xcc420c011ac040c,0xf8426b048842a05,0x34040e028841e21,0x241205048141202,0x381c0f07c3c1c05,0x81205048080e05,0x3c0a0f011300a07,0x28120504814d602,0x24a46b0503ca409,0x282006079100e0a,0x3014110383c8806,0x281852358281e52,0x3c140d050341409,0x148120a049480e0a,0x11088520381c1407,0x1f4143e168cc5a52,0x280e2d0a81c142d,0x110a44429028a452,0x148885205110880a,0x281e44079101444,0x1c660a3e9acfa0a,0x28a4520501c2a15,0x28d60a038282a0a,0x148a407050281e0a,0x380244220041407,0x1aa1e6a0214c1c67,0x124080e88010d404,0x28a45205124d46a,0x1ec0204220048801,0x10d40435005066a,0x1100204078062201,0x3fc1e56220048801,0x19cd4042b0281e01,0x14cce67021a8086a,0x288d46a35124ce04,0x10080a291481449,0x24086a02045446a,0x3cd40a021a8d449,0x1a8086a051a80816,0x28d4490481012a2,0xb41452290297c0e,0x109804010b41c04,0x280804748105a2d,0xb548c016a985a0a,0x488015f8385a7c,0xb45a2d810b54c44,0x3845b0707084d021,0x245a2d070b45a0d,0x105a2d118b54823,0xb41e2d020385a0d,0xb45a2d168381d10,0x28a452051a85a6b,0x840421010b4042d,0x38042d010385a02,0x84602119301c02,0x2909802168081c2d,0x381c0e072984221,0xb40e02030080e2d,0x28c5a23522904606,0x38420e169f14900,0x3004e2010304221,0xb442a41088e2421,0x34040e168854621,0x381c23048b41e02,0x1c462d070385a23,0xb40e020488c1202,0x3404091683c040e,0xb5bc2d1688d4823,0xa05ac0168a00854,0x105a4c140109804,0x2885a012211002ea,0x10145229028e42d,0x130083e2644c984c,0x61004141305004,0x1c944a22a0048844,0x130980405148a40a,0x2880c0408a894401,0xa014062612c084b,0x4f6043d8040828,0x289828020a22204,0x4500a260109828,0x130f644009100244,0x148147b052880271,0x19442652a37c1452,0x4505ae116bac9821,0x15098a5899314ea5,0x110024400b04984c,0x101a4c2640c98a7,0x130084c0200c1a4c,0x2954a04024240854,0x301a0d26130140a,0x1010085aa954a4c,0x341e8502038980d,0x1a8104c260209867,0x28a452051a8d66b]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8_5 : List (List Nat) := [[w102,w125,w155,w189,w202,w208,w212],[w102,w103,w125,w155,w189,w208,w212],[w102,w125,w155,w156,w189,w208,w212],[w102,w125,w155,w189,w208,w209,w212],[w102,w155,w189,w208,w210,w212],[w102,w104,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l8_5 : LevelN true n131_T 8 n131_d8_5 :=
  levelStep_fast (nl := 81) (nx := n131_x7) (hintWords 512 7 [0x3800621109944265,0x841021329504203,0x8412037100c1221,0x84ca2132884cb15,0x2941a03018344265,0x18060752a9c1008,0x2954aa50329c0e03,0x130a8a580a154aa5,0xcfe030400ca808,0x2941aa501834984c,0x130060d019301a03,0x201e030680c2c08,0x19c10a50419d6a0c,0xc0eb504130104c,0x389807018254a09,0x1301a03060341e03,0x2c1e0f012950aa5,0x85c802108081602,0x816020702c040e,0x8160211808460e,0x80e0b0103c160f,0x304207010181606,0x2c18028b0849802,0x38040905834040e,0x81223048080e23,0x3c160d010241607,0x2c2c211082c1c02,0x8c160f11838160e,0x38164c05930160b,0x84fc21118841c21,0x381c231082c424c,0x381c0b059301c23,0x1e4420f0788c1623,0x2442210180c4221,0x1e62e210480c9803,0x84f221078841021,0xc060d1083c4279,0x1c06060181c1e0d,0x3c98080403c0c4c,0x3c980f0783c1e0f,0x130100f0780c1e4c,0x34060d2600c1003,0xc1e0d0780c1a03,0xc18080680c9808,0x240615039301e4c,0x340e0308824987e,0x48060f07834060c,0x20984c041f8100f,0x3c1e0f07930100f,0x840421010140405,0x1c0a02028080a02,0x1c0e02038080a02,0x1cfc0202808fc05,0x180e06038184221,0x80e05028241205,0x180e060281c0406,0x30c423e031f80e7e,0x304221048840a21,0xb4662106008fc02,0x141209028841e21,0x14fc0206808ea05,0x1c0a2d0783c5a0d,0x141205038081202,0x3c047e028240a09,0x310663e048081205,0x12c0e7126130e23e,0x1300e060301c0e4b,0x1c4984c389301e0f,0x180c070392c9607,0x12c0e4c0783c9807,0x1300e060301c0e4b,0x1c0e07039301e0f,0x400c072581c9607,0x140e07010182207,0x846602108080a02,0x1404050101404c5,0x80a07010140407,0x80e050103c0a0f,0x304207010180a06,0x141802198846602,0x1dc040d028340475,0x81205048080e05,0x3c0a09010240a07,0x2c0c211082c1c02,0x141609028181606,0xf8168905858160b,0x244215028858c21,0x14420b108584289,0x318160b0b0141209,0x48141605]) n131_cfg n131_l7 n131_len7 rfl (by decide +kernel)
def n131_d8 : List (List Nat) := ((n131_d8_0 ++ (n131_d8_1 ++ n131_d8_2)) ++ (n131_d8_3 ++ (n131_d8_4 ++ n131_d8_5)))
theorem n131_l8 : LevelN true n131_T 8 n131_d8 := (LevelN_append (LevelN_append n131_l8_0 (LevelN_append n131_l8_1 n131_l8_2)) (LevelN_append n131_l8_3 (LevelN_append n131_l8_4 n131_l8_5)))
def n131_x8 := toC16 n131_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len8 : 66 = n131_d8.length := by decide +kernel
def n131_d9_0 : List (List Nat) := [[w102,w125,w155,w177,w189,w208,w212],[w73,w102,w125,w155,w189,w208,w212],[w76,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w189,w208,w212,w213],[w77,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w189,w208,w212,w214],[w102,w155,w189,w208,w212,w214],[w0,w102,w155,w189,w208,w212],[w60,w102,w125,w155,w189,w208,w212],[w30,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w189,w208,w212,w215],[w34,w102,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l9_0 : LevelN true n131_T 9 n131_d9_0 :=
  levelStep_fast (nl := 66) (nx := n131_x8) (hintWords 256 8 [0xc1e0e0c1f0c130c,0x200c1e140c1e0c0e,0xc1f200cc70e0c0e,0xc8200c20200c3320,0x1013110c0c1f130c,0x3d0e0e1f100c111f,0x1fc91e1f1f1f1f1f,0xc0e0c0e0e0c1e1e,0xc1e1f0c1f1f0c1e,0xc0e0eca0c1e0c1e,0xc111f150ccccb0e,0xc16cecd0c153311,0xd10e1f0e33d0cf16,0xe1f331f330ed20e,0x100e100e110e0e0e,0xcc0e0e0e1e0e0e0e,0xe150e0e0e0e0e0e,0xed30e150e110e0e,0xe0e0e0e0e160e0e,0xe0e0e0ec70e0e0e,0xe0e0e0e0e0e0e0e,0x71700e0e0e0e0e0e,0x70700e0e0e0e7170,0x717470d471707070,0x7570702f0e0e0e0e,0xe0e0e0ed62fd52f,0x70750e0e0e0ed70e,0x915071115097075,0x915071109150710,0x915071e09150733,0x151509750915070e,0xd809150716091507,0x933200907090609,0x15090e090e093e20,0x90f09150e091509,0x706070607060720,0xd906070709090706,0x7750e0e3e061107,0xf0f3e0711090915,0xf0f750709090733,0xe160f090709070e,0xe0e0e4d0e200e0f,0x160e0e0f0e7e0f0e,0xf16171616160e0f,0xf160f0e0f160f16,0x160f160f0f0f0f0f,0xf110f100f110f0f,0x7e7e0fda0e0e4d10,0xf1e16160f0f160f,0x7e0e0fdb16160f16,0xfdc160e0f0f160f,0xf0f0f0e0e160f0e,0xf150f110f150f0f,0x891616160e0e0f11,0x89104c1810dd8311,0x4cdfde1e4c111117,0xe0e0ed34c1e38d0,0x891189154ce04c0e,0x830e0e0e0e15e111,0x38200ec8200e890e,0x200e890e0e0e0e0e,0x89160e0e16160e0e,0x89830e0e89838983,0x7489e21689898989,0x898938e30e0e384c,0x890ee44c16164c90,0x16894c0e4c0e4c0e,0x1010061006111089,0x7171713e1e1e3e11,0xf0f16064b4b0671,0x10100610060e1016,0x611101006111017,0x611101006111010,0x611061006110610,0x1111101011101010,0x7171711010061006,0xf0f16064b4b0671,0x10100610061e1016,0xf7116064b4b061e,0x61006711016160f,0x64b064b060e1010,0x1011061506100615,0x71401e40c91e1011,0x1640d9111140d471,0x711ee5101018e216,0x161e9c11111ee671,0x11e9e810101ee716,0x71ec1616ebea7111,0x111611ed71101071,0x11111111111010ee,0x1111111111111111,0x1111111111111111,0x1e1e1e1e18111111,0x1111111174ab74ab,0x1e1e1e1e741616ab,0x1e16161e11111111,0x6d16166d11111111,0x1610100611111111,0x181010060e101006,0x1610100616101006,0x161010060e101006,0x1506100611061506,0x3e10060610111010,0x6714c4c713e1e1e,0x104c0f0f4c064b4b,0x606100610061006,0x1010061010060606,0x4b06714c4c711110,0x4b064c0f0f4c064b,0x4c160f0f714c064b,0xef0d0e0e4b064b06,0x100d118f0e0dcc7f,0xd0e0e0d110d107f,0x118f110d157f191e,0x167f160df07f150d,0x1e0d8f0e710ef10d,0xeb40d0db40e0d0e,0xe30eda0e750e8f0e,0x710d0d8f0d8f710d,0x8fe6718f8f8f8f8f,0x7f0d0e0d1e0d711e,0xd1e0d1e0d8f0d0e,0x6d330d8f0d33751e,0x758f756d0d6d0df2,0x1e1e1e0f16160f8f,0x7e7e0fd561b7611e,0xf0e16160f0f160f,0xf160ff3160e0f16,0xf0f0f160f160f16,0xf0f160f160f0f0f,0x1e100f110f100f11,0x160f7e7e0f1e1e1e,0x1b161616160f161e,0xf0f160f7e7e0f16,0x16160f0e0ff41616,0xf150f0f0f0f0f0e,0x16160f110f150f11,0xe60d04cf6f50e4c,0x104cf810f7831112,0x4c16161611111e12,0x4cf94c0e4c0e4cf0,0x3311121111b61215,0x83121a1e4cfb15fa,0x4c601e1e1e1e1283,0x164c33121260d64c,0x4c12831283124c16,0x1612121212128312,0x1e4c4c1e4c1e12e7,0x16161e4c1e12121e,0x4c4c121233161e16,0x1216124c4c4c4c]) n131_cfg n131_l8 n131_len8 rfl (by decide +kernel)
def n131_d9_1 : List (List Nat) := [[w102,w125,w155,w185,w189,w208,w212],[w102,w125,w155,w186,w189,w208,w212],[w1,w102,w125,w155,w189,w208,w212],[w102,w125,w155,w189,w206,w208,w212],[w2,w102,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l9_1 : LevelN true n131_T 9 n131_d9_1 :=
  levelStep_fast (nl := 66) (nx := n131_x8) (hintWords 512 7 [0x38660e038180c07,0x382afc0a8540e3e,0x1c1c0e070382a07,0x3901e0f0701c2a15,0x1c2a070301c0c07,0x442a1103a442a10,0x1c0c070301c2a07,0x1dd2060381c0e07,0x5466150a81c0c11,0x38ea0e1f0540e1e,0x442a150a81c6675,0x542a330783c7c07,0x542a070a8540e11,0x382afd0a8540e16,0x3f8ea15038542a15,0x1c2a073a8381e0f,0x3441ca2071c41c15,0x3a00ff07038a80e,0x38da0e0734c980e,0x38ea0e51039ae0e,0x1c54471511301c16,0x2892301081c422a2,0x39441026044da11,0x28944a2419c41c83,0x289d6ea3885944a2,0x40e041e261c4986d,0x1b41c54781303c54,0x1d544a22a3c8da0e,0x582c4c260582c4c,0x1d422a208a882a4c,0x39fc75070381c15,0x1302c0e071b41ca2,0x2882ca2260381c16,0x382c0f821301c0f,0x401e10078441e0e,0x3e0a4c0b03c220f,0x3c3816260789816,0x541e11078441e15,0x3c1c16078381c0f,0x381c0e55039a40e,0x3c1c0f071f81e0e,0x3c2c0f0b03c980f,0x3c1e0f078581e0e,0x581eec0b0581e0f,0x3cda0e072a82c0f,0x1301e0f2603cfc7e,0x3c2c4c079f81c0f,0x3c1e0f0b0381c0e,0xcc7c07030180e0f,0x1cea4c263087cc2,0x540e0e0ac182a15,0x3c1e4c038542a07,0x180e06038180e4c,0x5420070a81c0c07,0x540e110a8440f07,0x3b40c070381c0e07,0x1d4984c1f0182207,0x1c3c15198542a07,0x3c98070a8540e15,0x541c150a81c980f,0x1c2a15038540e75,0x542a072603c1e4c,0x1c22150a8442a15,0x4202a15038542a15,0x1c2a07070542a07,0x540e11038540e10,0x1c3c150a81c6615,0x1d42a15038382a15,0x1c22150a8542a07,0xf98a331f01c0c06,0x542a073ab14eac5,0x180e160783c2c07,0x1c0c070301c0c07,0x1c2c060381c0e07,0x1cea3e3a8f80c11,0x3c2c07088542a15,0x580e150a81c2c0f,0x542a15038581e0f,0x442a15]) n131_cfg n131_l8 n131_len8 rfl (by decide +kernel)
def n131_d9 : List (List Nat) := (n131_d9_0 ++ n131_d9_1)
theorem n131_l9 : LevelN true n131_T 9 n131_d9 := (LevelN_append n131_l9_0 n131_l9_1)
def n131_x9 := toC16 n131_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len9 : 17 = n131_d9.length := by decide +kernel
def n131_d10_0 : List (List Nat) := [[w102,w125,w155,w189,w208,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_l10_0 : LevelN true n131_T 10 n131_d10_0 :=
  levelStep_fast (nl := 17) (nx := n131_x9) (hintWords 256 8 [0x1e20c71e111d1d11,0xc9111120c8206d20,0x1e111e11cb20ca20,0x1111111191116d11,0x6d1ecfce11cdcc11,0xd11eb611111ed01e,0x6dd46d1111d3d21e,0x11d711d66dd5]) n131_cfg n131_l9 n131_len9 rfl (by decide +kernel)
def n131_d10 : List (List Nat) := n131_d10_0
theorem n131_l10 : LevelN true n131_T 10 n131_d10 := n131_l10_0
def n131_x10 := toC16 n131_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_len10 : 1 = n131_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n131_L : LowN true n131_R n131_T 11 :=
  lowSearch n131_B n131_l10 (by decide +kernel)


def raw : Nat := 12251474291589432516
def wit : Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [12, 11]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n131_T) (V := 13) (p0 := 2) (p1 := 3) (p2 := 7) (p3 := 23)
    (by decide +kernel) (by decide +kernel) n131_B n131_L h hlt

end PEqualNP.Outside.V_meta_127757__k13

theorem PEqualNP.Outside.V_meta_127757__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12251474291589432516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12251474291589432516 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127757__k13.upper, PEqualNP.Outside.V_meta_127757__k13.lower⟩
