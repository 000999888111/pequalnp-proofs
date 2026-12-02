import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127627__k13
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
def w0 : Nat := 9838263505978427528
def w1 : Nat := 17216961135462248174
def w2 : Nat := 17361641481138401520
def w3 : Nat := 12297829382473034410
def w4 : Nat := 14757395258967641292
def w5 : Nat := 17506321826814554866
def w6 : Nat := 12731870419501494448
def w7 : Nat := 17072280789786094828
def w8 : Nat := 3038287259199220266
def w9 : Nat := 12153149036796881064
def w10 : Nat := 3617008641903833650
def w11 : Nat := 723401728380766730
def w12 : Nat := 5787213827046133840
def w13 : Nat := 2459565876494606882
def w14 : Nat := 11574427654092267680
def w15 : Nat := 18085043209519168250
def w16 : Nat := 3472328296227680304
def w17 : Nat := 18374966859414961920
def w18 : Nat := 18446462603027742720
def w19 : Nat := 18229723555195321596
def w20 : Nat := 868082074056920076
def w21 : Nat := 10127624197330734220
def w22 : Nat := 4919131752989213764
def w23 : Nat := 13889313184910721216
def w24 : Nat := 18394107449893519172
def w25 : Nat := 13474975696904305408
def w26 : Nat := 18422818335611355050
def w27 : Nat := 6124988953138320640
def w28 : Nat := 14699973487531969536
def w29 : Nat := 57421771435671756
def w30 : Nat := 18446687779573189836
def w31 : Nat := 17940362863843014904
def w32 : Nat := 14178673876263027908
def w33 : Nat := 16366330776253424416
def w34 : Nat := 17231035099049422624
def w35 : Nat := 17510262536618963712
def w36 : Nat := 16204198715729174752
def w37 : Nat := 18158790778715962368
def w38 : Nat := 18432388630850633676
def w39 : Nat := 2314885530818453536
def w40 : Nat := 18216212550151634124
def w41 : Nat := 2296870857426870240
def w42 : Nat := 18438018216285503456
def w43 : Nat := 2233819500556328704
def w44 : Nat := 14767528512750406896
def w45 : Nat := 15046755950319947984
def w46 : Nat := 17014859018350423072
def w47 : Nat := 17294086455919964160
def w48 : Nat := 3395765934313451296
def w49 : Nat := 3674993371882992384
def w50 : Nat := 67555025218437360
def w51 : Nat := 17159539364026576418
def w52 : Nat := 3386758597617659648
def w53 : Nat := 17303093792615755808
def w54 : Nat := 3445306286140305360
def w55 : Nat := 13902824189954408688
def w56 : Nat := 14119000270653408240
def w57 : Nat := 17351508227355635916
def w58 : Nat := 3684000708578784032
def w59 : Nat := 17005851681654631424
def w60 : Nat := 1435544285891793900
def w61 : Nat := 5497853135693827148
def w62 : Nat := 12655308057587265440
def w63 : Nat := 4539697694678990592
def w64 : Nat := 4380943385415662796
def w65 : Nat := 15914838024376868060
def w66 : Nat := 15852912584593300480
def w67 : Nat := 61925439783567580
def w68 : Nat := 2583979714605229020
def w69 : Nat := 14051445245434970880
def w70 : Nat := 14916149568230969088
def w71 : Nat := 1157442765409226768
def w72 : Nat := 17523773541662651184
def w73 : Nat := 18388477864458649392
def w74 : Nat := 4323521613979991040
def w75 : Nat := 4340410370284600380
def w76 : Nat := 16888756304609340
def w77 : Nat := 9982943851654580874
def w78 : Nat := 2893606913523066920
def w79 : Nat := 1446803456761533460
def w80 : Nat := 4326899365240912908
def w81 : Nat := 2025524839466146844
def w82 : Nat := 13511005043687472
def w83 : Nat := 3219559910202027182
def w84 : Nat := 15857416252941196304
def w85 : Nat := 18172301783759649840
def w86 : Nat := 2238323168904224528
def w87 : Nat := 4553208699722678064
def w88 : Nat := 1080880403494997760
def w89 : Nat := 8102099357864587376
def w90 : Nat := 3458817291183992832
def w91 : Nat := 2372870260797612270
def w92 : Nat := 16208139425533583598
def w93 : Nat := 17348130476094714048
def w94 : Nat := 17213020425657839328
def w95 : Nat := 17063273453090303180
def w96 : Nat := 16141147358858633216
def w97 : Nat := 63051356870541536
def w98 : Nat := 922126094231669964
def w99 : Nat := 14973571339666640844
def w100 : Nat := 2459002917951119904
def w101 : Nat := 70932776479359228
def w102 : Nat := 18442521884633399280
def w103 : Nat := 3688504376926679856
def w104 : Nat := 15983518966682279376
def w105 : Nat := 14770906264011328764
def w106 : Nat := 17438203843052630528
def w107 : Nat := 18384537154654240546
def w108 : Nat := 15924971278159633664
def w109 : Nat := 2373433219341099248
def w110 : Nat := 3182967604875373612
def w111 : Nat := 17577817561837401072
def w112 : Nat := 18433514547937607632
def w113 : Nat := 14988208261797302272
def w114 : Nat := 3679497040230888208
def w115 : Nat := 58547688522645712
def w116 : Nat := 1081443362038484738
def w117 : Nat := 14709543782771248162
def w118 : Nat := 3684563667122271010
def w119 : Nat := 3396328892856938274
def w120 : Nat := 15118814643886281168
def w121 : Nat := 216176080698999552
def w122 : Nat := 18429010879589711808
def w123 : Nat := 17307597460963651632
def w124 : Nat := 11595820078744772844
def w125 : Nat := 18420003542893920160
def w126 : Nat := 16126510436727971788
def w127 : Nat := 6845575888801652480
def w128 : Nat := 18441395967546425324
def w129 : Nat := 17298590124267859984
def w130 : Nat := 66429108131463404
def w131 : Nat := 1369115177760330496
def w132 : Nat := 12898506148373639936
def w133 : Nat := 14736002834315136128
def w134 : Nat := 1125917086973956000
def w135 : Nat := 17339123139398922400
def w136 : Nat := 17050888365133589664
def w137 : Nat := 13835269164735971328
def w138 : Nat := 12460524401540771052
def w139 : Nat := 14902075604643794638
def w140 : Nat := 3526372316402430192
def w141 : Nat := 18436892299198529500
def w142 : Nat := 2522054274821661440
def w143 : Nat := 15055763287015739632
def w144 : Nat := 16091607007031779152
def w145 : Nat := 15875430926332779600
def w146 : Nat := 5826620925090222300
def w147 : Nat := 11538398307309101088
def w148 : Nat := 17207390840222969548
def w149 : Nat := 1166450102105018416
def w150 : Nat := 5832250510525092080
def w151 : Nat := 13416428008381659696
def w152 : Nat := 913681716079365294
def w153 : Nat := 12258985242972432928
def w154 : Nat := 881593079100607548
def w155 : Nat := 2353729670319055018
def w156 : Nat := 16073592333640195856
def w157 : Nat := 14929660573274656560
def w158 : Nat := 14713484492575657008
def w159 : Nat := 1094391408538685232
def w160 : Nat := 2531624570060940066
def w161 : Nat := 16186184042337591456
def w162 : Nat := 3434610073814052778
def w163 : Nat := 17053703157851024554
def w164 : Nat := 8070573679429316608
def w165 : Nat := 10304393179985645312
def w166 : Nat := 9291067801709084912
def w167 : Nat := 8574984534393648896
def w168 : Nat := 13513256877861419912
def w169 : Nat := 17908837185407744136
def w170 : Nat := 8606510212828919664
def w171 : Nat := 9869789184413698296
def w172 : Nat := 10342674360942759816
def w173 : Nat := 17447774138291909154
def w174 : Nat := 2518113565017252594
def w175 : Nat := 6866968313454157644
def w176 : Nat := 12943542831852598176
def w177 : Nat := 14844090874664635904
def w178 : Nat := 3530875984750326016
def w179 : Nat := 18288271243717967308
def w180 : Nat := 17654379923751630080
def w181 : Nat := 14846905667382070794
def w182 : Nat := 17709549861013353924
def w183 : Nat := 778571665642490574
def w184 : Nat := 4254277713131092746
def w185 : Nat := 18017488184300730890
def w186 : Nat := 16195191379033383104
def w187 : Nat := 15923845361072659708
def w188 : Nat := 16915778314696714944
def w189 : Nat := 12249977906276641280
def w190 : Nat := 6123863036051346684
def w191 : Nat := 12541590431802895884
def w192 : Nat := 14766965554206919918
def w193 : Nat := 13898320521606512864
def w194 : Nat := 3463320959531888656
def w195 : Nat := 18220716218499529948
def w196 : Nat := 17316604797659443280
def w197 : Nat := 13901135314323947754
def w198 : Nat := 47851476196393130
def w199 : Nat := 18182435037542415444
def w200 : Nat := 3511172435728281786
def w201 : Nat := 3026465129785993728
def w202 : Nat := 9271364252687040682
def w203 : Nat := 17564306556793713600
def w204 : Nat := 935637099275357436
def w205 : Nat := 12105860519143974912
def w206 : Nat := 191968863329059498
def w207 : Nat := 17269879238550024106
def w208 : Nat := 15010726603536781392
def w209 : Nat := 2497847057451721386
def w210 : Nat := 2350914877601620128
def w211 : Nat := 1175457438800810064
def w212 : Nat := 11577242446809702570
def w213 : Nat := 5823243173829300432
def w214 : Nat := 5769199153654550544
def w215 : Nat := 759431075163933322
def w216 : Nat := 17505758868271067888
def w217 : Nat := 11718545041224934048
def w218 : Nat := 12153711995340368042
def w219 : Nat := 5533882482476993740
def w220 : Nat := 3074316605982386858
def w221 : Nat := 11683078652985254434
def w222 : Nat := 17216398176918761196
def w223 : Nat := 1229501458975559952
def w224 : Nat := 9838826464521914506
def w225 : Nat := 17072843748329581806
def w226 : Nat := 17289019829028581358
def w227 : Nat := 2315448489361940514
def w228 : Nat := 11719107999768421026
def w229 : Nat := 12259548201515919906
def w230 : Nat := 17365019232399323388
def w231 : Nat := 2449995581255328256
def w232 : Nat := 9847833801217706154
def w233 : Nat := 11529390970613309440
def w234 : Nat := 768438411859724970
def w235 : Nat := 12295014589755599520
def w236 : Nat := 14754017507706719424
def w237 : Nat := 17361588498421825728
def w238 : Nat := 18442465603381939392
def w239 : Nat := 17365810674613076172
def w240 : Nat := 264913582878960
def w241 : Nat := 6076574518398440532
def w242 : Nat := 18378344610675883788
def w243 : Nat := 12649678472152395660
def w244 : Nat := 6148826365234054400
def w245 : Nat := 18446479095702163200
def w246 : Nat := 18397485201154441040
def w247 : Nat := 12610271374108307200
def w248 : Nat := 18446650250148948650
def w249 : Nat := 242837450972380
def w250 : Nat := 14761898927315537116
def w251 : Nat := 12288259087233755784
def w252 : Nat := 6144129543616877892
def w253 : Nat := 1128731879691390890
def w254 : Nat := 5796221163741925488
def w255 : Nat := 6147507294877799760
def w256 : Nat := 12658122850304700330
def w257 : Nat := 15986896717943201244
def w258 : Nat := 18446639212082995360
def w259 : Nat := 18377781652132396810
def w260 : Nat := 18446473641093696010
def w261 : Nat := 22518341739479120
def w262 : Nat := 18082228416801733360
def w263 : Nat := 18446649520004508160
def w264 : Nat := 18446463333172183210
def w265 : Nat := 15982393049595305420
def w266 : Nat := 3689330050029789730
def w267 : Nat := 17361553176610775200
def w268 : Nat := 1085097073538173450
def w269 : Nat := 18441958926089912302
def w270 : Nat := 9570295239278626
def w271 : Nat := 18062524867779689130
def w272 : Nat := 18446612720724707464
def w273 : Nat := 12297791853048793224
def w274 : Nat := 187647121205930
def w275 : Nat := 225176545447116
def w276 : Nat := 6126114870225294596
def w277 : Nat := 1085086035472220160
def w278 : Nat := 506373483220369408
def w279 : Nat := 18413248040372076424
def w280 : Nat := 1083695196212432650
def w281 : Nat := 8608349214746279936
def w282 : Nat := 1012762419733073422
def w283 : Nat := 12587190073825341102
def w284 : Nat := 12316969972951591662
def w285 : Nat := 18229723550950883328
def w286 : Nat := 18374966859430690800
def w287 : Nat := 18446744072277895850
def w288 : Nat := 18446462603027804400
def w289 : Nat := 1414812756
def w290 : Nat := 1085102592486935050
def w291 : Nat := 4244438268
def w292 : Nat := 18229723553780508840
def w293 : Nat := 14757395255531667456
def w294 : Nat := 18432388630853779452
def w295 : Nat := 18446742978492891120
def w296 : Nat := 18446744069414584320
def w297 : Nat := 12659530246579202730
def w298 : Nat := 18424224980350467840
def w299 : Nat := 18446479160126668800
def w300 : Nat := 17361641479790960800
def w301 : Nat := 18446727515178967200
def w302 : Nat := 1431654480
def w303 : Nat := 18446479158695037450
def w304 : Nat := 18446744073456906480
def w305 : Nat := 18229723551152999436
def w306 : Nat := 4042322160
def w307 : Nat := 18229723553847880876
def w308 : Nat := 18374966859420204880
def w309 : Nat := 18446462603027763280
def w310 : Nat := 18229723554993205488
def w311 : Nat := 18229723555195256832
def w312 : Nat := 18229723555195300008
def w313 : Nat := 1085102593632259662
def w314 : Nat := 1085102592554307086
def w315 : Nat := 1085102592318504960
def w316 : Nat := 14757448241684217084
def w317 : Nat := 18229723554386857164
def w318 : Nat := 18229723554925833452
def w319 : Nat := 3974950124
def w320 : Nat := 3689295832025334274
def w321 : Nat := 18446744070846238800
def w322 : Nat := 18374403899456662186
def w323 : Nat := 18374403899524034222
def w324 : Nat := 2863311530
def w325 : Nat := 3689348813882916864
def w326 : Nat := 1085367505901383920
def w327 : Nat := 12659337080425021440
def w328 : Nat := 3689295832025333760
def w329 : Nat := 18446479159874027520
def w330 : Nat := 18442520853841248000
def w331 : Nat := 5859553999884210256
def w332 : Nat := 17578661999652630768
def w333 : Nat := 17578661995559780352
def w334 : Nat := 18446727516610621680
def w335 : Nat := 17361641477096079360
def w336 : Nat := 18446744073625336570
def w337 : Nat := 1347440720
def w338 : Nat := 18446744073709486080
def w339 : Nat := 281470681743360
def w340 : Nat := 18446744073709529770
def w341 : Nat := 281470681787050
def w342 : Nat := 14974415776319703690
def w343 : Nat := 17361641480329937088
def w344 : Nat := 1085102592520621068
def w345 : Nat := 18446744073423220462
def w346 : Nat := 17361641480868913376
def w347 : Nat := 281470681804526
def w348 : Nat := 3689348814455579170
def w349 : Nat := 14757395259776105724
def w350 : Nat := 868082075134872652
def w351 : Nat := 14757395259237129436
def w352 : Nat := 14974415777465028302
def w353 : Nat := 217020518497387010
def w354 : Nat := 18446479160126671370
def w355 : Nat := 16557098928650
def w356 : Nat := 3689348814741897216
def w357 : Nat := 17361641481138339840
def w358 : Nat := 1085102592571146240
def w359 : Nat := 3689348814741905954
def w360 : Nat := 17361641481138380960
def w361 : Nat := 1085102592571148810
def w362 : Nat := 6148909172203540560
def w363 : Nat := 18446727512315658240
def w364 : Nat := 4294963440
def w365 : Nat := 18446744069414646000
def w366 : Nat := 18446479155831767040
def w367 : Nat := 868082078099242236
def w368 : Nat := 17578661999652569088
def w369 : Nat := 12659530246646574766
def w370 : Nat := 18085043208171727530
def w371 : Nat := 868082077290777804
def w372 : Nat := 14757395255733783564
def w373 : Nat := 18446462598985482240
def w374 : Nat := 71776119062200320
def w375 : Nat := 14974415777431342284
def w376 : Nat := 193166154181290
def w377 : Nat := 17361376567555522560
def w378 : Nat := 18446744072850558156
def w379 : Nat := 18446744070223048752
def w380 : Nat := 14974415773995368448
def w381 : Nat := 17578661999602102512
def w382 : Nat := 13889313185719185648
def w383 : Nat := 3689348814691381296
def w384 : Nat := 281470681805040
def w385 : Nat := 17361658038237327600
def w386 : Nat := 17361376567555584240

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,1,10,3,12,13,6,7,15,2,9,4,5,11]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w3,w6,w4],[w3,w7,w2],[w8,w4,w2],[w9,w4,w2],[w10,w3,w2],[w11,w12,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 8 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w13,w3,w4,w2],[w14,w3,w4,w2],[w3,w4,w2,w15],[w11,w3,w4,w2],[w16,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 8) (nx := s0_x_2) (decHints s0_P 10 [581519483136]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 7 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 7) (nx := s0_x_3) (decHints s0_P 12 [451118976617130256]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 1231753293149507864
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (1085102592571150095,5,[0,1,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(1085102592571150095,5,[0,1,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[3,4,8,12],[0,1,2,7,11,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [8,16,256,4096]
def s1_QM : List Nat := [1,2,4,128,2048,8192,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 127 4 7 128 2113665 268435455 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [49120]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 6292657140609057364
def s2_R : List Nat := [0,1,2,3,4]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (281470681808895,6,[0,3,1,2],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
def s2_Z : List SliceD := [(281470681808895,6,[0,3,1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,25,26,28],[0,3,5,10,12,17,27,29])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,16,33554432,67108864,268435456]
def s2_QM : List Nat := [1,8,32,1024,4096,131072,134217728,536870912]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 255 5 8 256 4311810305 1099511627775 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_6 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_6 : LevelN true s2_T 6 s2_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [131040]) s2_cfg (LevelN_nil true s2_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T : Nat := 6221254864074593878
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,16]
def s3_QM : List Nat := [1,8,32]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 3 3 8 73 511 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,3,1,2,5]]
def s3_d_1 : List (List Nat) := [[w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w4,w19],[w3,w19],[w20,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 3 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 3) (nx := s3_x_2) (decHints s3_P 5 [274960]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 18325426507588107856
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[4,6,9,10,13],[0,2,5,7,8])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [16,64,512,1024,8192]
def s4_QM : List Nat := [1,4,32,128,256]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 31 5 5 32 1082401 33554431 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 8970181431921507452
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64]
def s5_QM : List Nat := [1,2,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w21,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w0,w4,w2],[w22,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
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
def s6_d_1 : List (List Nat) := [[w14,w23],[w16,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w14,w4,w2],[w16,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [16]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 2 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w3,w4,w2]]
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
def s7_d_2 : List (List Nat) := [[w3,w4,w2]]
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
theorem s8_s_0 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s5_B s5_L (by decide +kernel)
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
def s8_d_3 : List (List Nat) := [[w21,w3,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [5]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 1 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w0,w3,w4,w2,w17],[w22,w3,w4,w2,w17],[w3,w23,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 1) (nx := s8_x_3) (decHints s8_P 7 [24389168]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 3 = s8_d_4.length := rfl
def s8_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 3) (nx := s8_x_4) (decHints s8_P 23 [2381052768370114840,8623554817]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 6365935209750747224
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide +kernel)
def s9_PM : List Nat := [8,16,64]
def s9_QM : List Nat := [1,2,4,32,128]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w3,w5],[w9,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w3,w2],[w13,w3,w2],[w3,w2,w19],[w20,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [12816]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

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
def s10_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 3 := lowSearch s10_B s10_l_2 (by decide +kernel)

def s11_T : Nat := 8343045614477013960
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s11_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s11_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_3 : SliceProp true s11_R s11_T (14757395258967641292,3,[3,0,2],false) := mkSlice (w := 2) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(17361641481138401520,4,[0,1,3],false),(6148914691236517205,3,[1,2,3],false),(14757395258967641292,3,[3,0,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_3
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[(3,0,1),(3,3,2)]),(2,[]),(3,[]),(0,[]),(1,[]),(1,[(3,0,1)]),(0,[(2,0,1)]),(0,[(1,1,2)]),(1,[(3,0,2)])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[3,6,7,8,9,12,14],[1,2,4,10,11,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,64,128,256,512,4096,16384]
def s11_QM : List Nat := [2,4,16,1024,2048,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 10 10 63 7 6 64 69810262081 4398046511103 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[2,5,3,4,0,1,10,11,6,7,12,13,8,9,14,15],[16]]
def s11_d_3 : List (List Nat) := [[w3,w4,w2,w24],[w3,w25,w4,w2],[w22,w4,w2,w24],[w22,w25,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 4 [21588]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
theorem s11_n_3 : 4 = s11_d_3.length := rfl
def s11_d_4 : List (List Nat) := [[w0,w4,w2,w17],[w22,w3,w4,w2,w17],[w22,w4,w2,w17],[w3,w4,w2,w17,w26],[w27,w3,w4,w2,w17],[w3,w28,w4,w2,w17],[w29,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 4) (nx := s11_x_3) (decHints s11_P 23 [10378968060867510304,185138809768]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 7 = s11_d_4.length := rfl
def s11_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 7) (nx := s11_x_4) (decHints s11_P 28 [49593476545184352,16223569268419211579,1]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 6152010963225695584
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s12_B s6_B s6_L (by decide +kernel)
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(71777214294589695,4,[0,1,2],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[5,6,10],[1,2,4,7,11,13])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [32,64,1024]
def s12_QM : List Nat := [2,4,16,128,2048,8192]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 3 3 63 3 6 64 4161 262143 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2]]
def s12_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 19 [2306175069813871072,303960064]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 8609287407402636616
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (225176545447116,4,[0,2,3],false) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (71777214294589695,6,[1,0,2,4],false) := mkSlice (w := 0) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (1085102592571150095,6,[1,0,4,3],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (281470681808895,6,[0,2,1,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(225176545447116,4,[0,2,3],false),(3689348814741910323,4,[0,2,3,4],false),(71777214294589695,6,[1,0,2,4],false),(1085102592571150095,6,[1,0,4,3],false),(14757170082422194176,4,[0,2,3],false),(281470681808895,6,[0,2,1,3],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1),(1,0,3)]),(3,[]),(3,[(0,0,1)]),(2,[]),(2,[(0,0,1)]),(4,[]),(3,[(2,0,1)]),(2,[(2,0,1)]),(3,[(1,0,2)]),(2,[(1,0,3)]),(5,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,6,8,10,12,14,17,20,21,24,25,29],[1,2,4,7,11,13,16,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,64,256,1024,4096,16384,131072,1048576,2097152,16777216,33554432,536870912]
def s13_QM : List Nat := [2,4,16,128,2048,8192,65536,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 13 13 255 12 8 256 (ofL [72340172838076673,269488144]) (ofL [1152921504606846975,68719476735]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,3,5,1,10,7,11,13,2,4,6,8,9,14,15,12]]
def s13_d_5 : List (List Nat) := [[w0,w3,w2,w17,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 8 [8913664]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 1 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w0,w3,w4,w2,w17,w18],[w22,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 1) (nx := s13_x_5) (decHints s13_P 71 [5787164700191032064,693562040001967328,360905561036492848,16172438473251429893,4919695294534655553,2016]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 3 = s13_d_6.length := rfl
def s13_d_7 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := levelStep_fast (nl := 3) (nx := s13_x_6) (decHints s13_P 40 [1176848948306030599,1490695531110866960,37383680626977]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 8 := lowSearch s13_B s13_l_7 (by decide +kernel)

def s14_T : Nat := 1446803456761533460
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [4,16]
def s14_QM : List Nat := [1,8,32,64]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 15 2 4 16 17 255 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,2,3]]
def s14_d_1 : List (List Nat) := [[w1,w15],[w22,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_1 : LevelN true s14_T 1 s14_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 0) rfl rfl (by decide +kernel)
def s14_x_1 := toC16 s14_d_1
theorem s14_n_1 : 2 = s14_d_1.length := rfl
def s14_d_2 : List (List Nat) := [[w3,w4,w15],[w22,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_2 : LevelN true s14_T 2 s14_d_2 := levelStep_fast (nl := 2) (nx := s14_x_1) (decHints s14_P 2 [16]) s14_cfg s14_l_1 s14_n_1 rfl (by decide +kernel)
def s14_x_2 := toC16 s14_d_2
theorem s14_n_2 : 2 = s14_d_2.length := rfl
def s14_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 2) (nx := s14_x_2) (decHints s14_P 4 [12306]) s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 3761688987579986996
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [4,16,32]
def s15_QM : List Nat := [1,2,8,64,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 31 3 5 32 1057 32767 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3]]
def s15_d_1 : List (List Nat) := [[w4,w31],[w32,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_1 : LevelN true s15_T 1 s15_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 0) rfl rfl (by decide +kernel)
def s15_x_1 := toC16 s15_d_1
theorem s15_n_1 : 2 = s15_d_1.length := rfl
def s15_d_2 : List (List Nat) := [[w0,w4,w2],[w22,w4,w2],[w4,w2,w15],[w11,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 2) (nx := s15_x_1) (decHints s15_P 2 [16]) s15_cfg s15_l_1 s15_n_1 rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 4 = s15_d_2.length := rfl
def s15_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 4) (nx := s15_x_2) (decHints s15_P 4 [12816]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 2026650756553120800
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (18374966859414961920,4,[0,2,1],false) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (12297829382473034410,5,[1,3,2],false) := mkSlice (w := 1) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,2,1],false),(12297829382473034410,5,[1,3,2],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_4
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,1,2)]),(1,[(0,1,2),(0,0,2)]),(1,[(3,0,2),(3,1,2)]),(2,[(3,0,1),(3,0,2)]),(2,[(1,0,1),(1,0,2)]),(3,[(0,0,1),(1,3,2)]),(3,[(2,0,2),(3,3,1)]),(4,[(0,1,2),(1,3,0)]),(4,[]),(4,[(3,0,2),(2,0,2)]),(2,[(1,0,1)]),(1,[]),(4,[(0,0,2),(3,3,1)]),(3,[(2,0,2)]),(2,[(3,0,1)]),(0,[(3,0,2),(3,1,2)]),(4,[(3,0,1),(3,3,2)]),(0,[]),(4,[(1,0,2),(0,3,1)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(4,[(2,0,2)]),(3,[(1,0,2)]),(4,[(1,0,2),(2,3,1)]),(4,[(0,0,2)]),(4,[(3,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(1,[(0,0,2)]),(4,[(0,0,1),(1,0,1)]),(4,[(0,1,2),(3,3,0)]),(4,[(1,1,2),(0,3,0)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(4,[(2,0,1)]),(4,[(3,1,2),(2,1,2)]),(4,[(0,0,2),(1,3,1)]),(4,[(2,0,1),(1,3,2)]),(4,[(3,0,1),(1,3,2)]),(3,[(0,0,1)]),(2,[(3,0,2)]),(4,[(1,1,2),(2,3,0)]),(4,[(2,1,2)]),(2,[]),(2,[(1,0,2)]),(4,[(1,0,1)]),(3,[(3,0,1)]),(4,[(2,0,1),(3,3,2)]),(4,[(3,0,2)]),(3,[]),(4,[(0,0,1)])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,10,11,12],[0,1,2,3,4,6,7,8,9,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,1024,2048,4096]
def s16_QM : List Nat := [1,2,4,8,16,64,128,256,512,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 56 56 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[17,11,8,14,13,48,19,20,10,54,21,45,24,44,23,0],[3,31,5,6,37,22,53,25,49,33,27,30,7,16,50,47],[51,56,440,38,29,1,2,4,55,63,83,57,9,58,12,18],[65,68,69,84,32,15,78,92,107,59,74,76,77,98,104,105],[106,108,109,62,64,67,70,72,75,79,85,93,94,95,99,100],[103,61,66,86,87,89,96,97,101,102,112,116,144,39,201,46],[60,71,81,82,88,91,111,119,134,143,145,147,148,149,157,159],[160,184,197,204,255,319,73,80,90,110,113,114,115,28,118,121],[122,126,129,131,132,133,135,139,150,162,168,169,171,172,188,190],[196,205,207,208,210,218,221,233,347,52,120,123,124,125,127,130],[136,146,151,153,154,156,158,164,166,167,178,179,180,181,182,189],[191,192,193,194,198,199,200,202,203,209,214,215,219,220,222,228],[230,231,259,273,274,277,283,288,291,313,314,323,324,326,333,339],[441,442,443,444,459,26,36,117,128,137,138,140,141,142,152,161],[165,170,173,41,183,186,187,195,206,211,212,213,217,223,224,226],[229,232,234,236,238,239,242,247,249,250,253,256,257,258,261,296],[299,311,321,322,327,332,336,338,340,155,163]]
def s16_d_1 : List (List Nat) := [[w33,w17],[w34,w35]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 2 = s16_d_1.length := rfl
def s16_d_2_0 : List (List Nat) := [[w36,w37,w38],[w39,w36,w37],[w36,w37,w40],[w41,w4,w2],[w36,w40,w42],[w43,w36,w40],[w3,w44,w45],[w46,w47,w2],[w46,w47],[w48,w49,w4],[w48,w49],[w50,w51,w5],[w52,w4,w53],[w13,w44,w45],[w44,w45],[w49,w44,w45]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_0 : LevelN true s16_T 2 s16_d_2_0 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 2 [44107]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2_1 : List (List Nat) := [[w48,w49,w45],[w54,w4,w2],[w13,w55,w37],[w13,w56,w17],[w3,w7,w57],[w58,w59,w2],[w14,w7,w57],[w7,w57],[w46,w7,w47],[w7,w47,w57],[w60,w4,w2],[w61,w62,w38],[w63,w14,w40],[w64,w14,w17],[w50,w63,w65],[w63,w55,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_1 : LevelN true s16_T 2 s16_d_2_1 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 1 [188]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2_2 : List (List Nat) := [[w39,w63,w65],[w55,w66,w65],[w67,w55,w65],[w68,w4,w2],[w39,w69,w17],[w39,w70,w35],[w71,w72,w17],[w71,w35,w73],[w39,w16,w74],[w39,w74,w3],[w39,w74,w75],[w39,w74,w17],[w39,w74],[w76,w39,w75],[w71,w16,w74],[w74,w77,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_2 : LevelN true s16_T 2 s16_d_2_2 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 11 [6614676710432140379,5987276]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2_3 : List (List Nat) := [[w78,w16,w74],[w79,w16,w74],[w39,w80,w17],[w20,w34,w17],[w81,w17,w73],[w82,w81,w17],[w83,w16,w17],[w16,w46,w47],[w48,w16,w49],[w16,w84,w47],[w71,w47,w85],[w86,w16,w49],[w71,w49,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2_3 : LevelN true s16_T 2 s16_d_2_3 := levelStep_fast (nl := 2) (nx := s16_x_1) (decHints s16_P 9 [10073562170532826715,204]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_d_2 : List (List Nat) := ((s16_d_2_0 ++ s16_d_2_1) ++ (s16_d_2_2 ++ s16_d_2_3))
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := (LevelN_append (LevelN_append s16_l_2_0 s16_l_2_1) (LevelN_append s16_l_2_2 s16_l_2_3))
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 61 = s16_d_2.length := rfl
def s16_d_3_0 : List (List Nat) := [[w49,w45,w2,w17],[w88,w49,w89,w3],[w36,w19,w17,w38],[w1,w2,w37,w38],[w39,w36,w19,w17],[w4,w36,w37,w17],[w4,w36,w37],[w4,w7,w47,w17],[w1,w2,w37,w40],[w90,w4,w36,w17],[w91,w4,w2,w17],[w4,w70,w36,w17],[w16,w49,w36,w17],[w88,w16,w49,w1],[w16,w36,w7,w17],[w16,w4,w92,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_0 : LevelN true s16_T 3 s16_d_3_0 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 19 [13894117687189855115,3277295810714580673,23324]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_1 : List (List Nat) := [[w88,w4,w36,w38],[w4,w36,w93,w17],[w4,w92,w2,w38],[w88,w49,w4,w36],[w49,w4,w94,w2],[w49,w4,w92,w2],[w36,w95,w2,w17],[w4,w96,w2,w42],[w58,w36,w2,w17],[w4,w36,w47,w42],[w97,w43,w4,w2],[w43,w4,w36,w47],[w36,w2,w40,w17],[w4,w36,w40,w17],[w36,w47,w40,w17],[w36,w40,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_1 : LevelN true s16_T 3 s16_d_3_1 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 20 [8897806421792160587,9564737549059305453,322883941679]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_2 : List (List Nat) := [[w98,w36,w47,w17],[w4,w99,w36,w17],[w100,w94,w2,w17],[w101,w3,w4,w45],[w50,w3,w28,w45],[w49,w3,w45,w102],[w103,w3,w45,w17],[w13,w3,w44,w2],[w49,w3,w104,w2],[w46,w2,w17],[w39,w28,w47,w2],[w39,w28,w47,w17],[w39,w28,w47],[w50,w39,w28,w2],[w88,w39,w28,w17],[w88,w39,w4,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_2 : LevelN true s16_T 3 s16_d_3_2 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 27 [13747255164840447772,5452869504453021943,13022361421692123407,6286569158071]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_3 : List (List Nat) := [[w39,w4,w93,w17],[w88,w39,w49,w4],[w39,w49,w47,w17],[w88,w39,w49,w17],[w88,w39,w49],[w39,w105,w2,w17],[w48,w4,w17],[w51,w2,w5,w17],[w50,w13,w28,w5],[w13,w28,w2,w106],[w13,w105,w5,w17],[w52,w4,w2,w107],[w4,w45,w53,w17],[w49,w45,w108,w2],[w109,w4,w45,w17],[w50,w4,w45,w108]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_3 : LevelN true s16_T 3 s16_d_3_3 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 24 [13195472534584904541,14247717353318373560,6577180511063220474,139]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_4 : List (List Nat) := [[w101,w13,w4,w45],[w50,w13,w28,w45],[w13,w52,w49,w2],[w13,w49,w45,w102],[w13,w103,w45,w17],[w13,w105,w45,w17],[w16,w45,w65,w17],[w110,w4,w45,w17],[w101,w4,w45],[w16,w49,w45,w17],[w28,w45,w47,w2],[w50,w28,w45,w2],[w50,w28,w45],[w55,w4,w45,w17],[w49,w4,w45,w102],[w49,w45,w111,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_4 : LevelN true s16_T 3 s16_d_3_4 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 19 [13309134965489548669,12478543258960902324,9133485]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_5 : List (List Nat) := [[w49,w55,w45,w17],[w49,w45,w2,w112],[w52,w49,w45,w2],[w49,w45,w102],[w4,w113,w2,w112],[w114,w45,w2,w17],[w115,w52,w4,w2],[w50,w52,w4,w45],[w103,w4,w45,w17],[w103,w45,w17],[w48,w4,w45,w17],[w105,w45,w2,w17],[w4,w105,w45,w17],[w116,w13,w49,w4],[w13,w49,w117,w2],[w116,w13,w49]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_5 : LevelN true s16_T 3 s16_d_3_5 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 18 [12752142661034347437,4446173507058449423,243617501037]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_6 : List (List Nat) := [[w4,w113,w53,w17],[w108,w51,w2,w17],[w49,w118,w108,w2],[w13,w105,w108,w2],[w13,w55,w19,w17],[w13,w49,w2,w37],[w13,w90,w2,w37],[w13,w49,w70,w2],[w88,w13,w16,w49],[w119,w16,w4,w17],[w13,w51,w47,w2],[w50,w13,w51,w2],[w13,w44,w2],[w119,w28,w2,w17],[w119,w4,w2,w38],[w49,w4,w104,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_6 : LevelN true s16_T 3 s16_d_3_6 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 13 [11599801153974447213,12160587357019]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_7 : List (List Nat) := [[w119,w49,w4,w2],[w13,w90,w111,w17],[w49,w120,w2,w17],[w121,w13,w55,w17],[w88,w13,w49,w55],[w13,w49,w104,w2],[w49,w104,w2],[w13,w49,w44,w2],[w119,w49,w2,w17],[w13,w119,w49,w2],[w3,w7,w2,w122],[w88,w3,w7,w38],[w3,w7,w123,w17],[w29,w3,w7,w47],[w14,w3,w4,w57],[w124,w3,w4,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_7 : LevelN true s16_T 3 s16_d_3_7 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 13 [13127990512676835163,4223201614710200]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_8 : List (List Nat) := [[w58,w7,w2,w17],[w4,w59,w2,w125],[w126,w7,w2,w17],[w127,w7,w2,w38],[w127,w4,w7,w47],[w14,w7,w2,w122],[w88,w14,w7,w38],[w14,w7,w93,w17],[w14,w7,w123,w17],[w29,w14,w7,w47],[w14,w4,w59,w47],[w110,w7,w2,w17],[w7,w2,w122],[w16,w7,w47,w17],[w88,w4,w7,w38],[w4,w7,w93,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_8 : LevelN true s16_T 3 s16_d_3_8 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 17 [15327077419078062351,5439051865865766843,123]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_9 : List (List Nat) := [[w59,w7,w2,w38],[w88,w7,w38],[w7,w93,w2,w17],[w46,w7,w2,w17],[w7,w123,w2,w17],[w7,w123,w17],[w29,w7,w47,w2],[w29,w7,w47],[w88,w49,w4,w7],[w4,w59,w2,w128],[w4,w59,w7,w47],[w4,w7,w129,w17],[w130,w131,w4,w2],[w130,w4,w7,w47],[w7,w2,w40,w17],[w7,w47,w40,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_9 : LevelN true s16_T 3 s16_d_3_9 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 27 [14901355066422164428,1113224432119445436,14390364406015178686,34846599158661882]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_10 : List (List Nat) := [[w98,w7,w47,w17],[w88,w14,w132,w4],[w88,w61,w14,w38],[w61,w14,w93,w17],[w61,w62,w4,w17],[w14,w133,w47,w2],[w14,w133,w47],[w131,w58,w2,w17],[w134,w14,w4,w47],[w127,w62,w4,w17],[w127,w14,w4,w93],[w127,w4,w47,w135],[w63,w14,w4,w47],[w90,w63,w14,w4],[w14,w23,w40,w17],[w14,w4,w70,w47]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_10 : LevelN true s16_T 3 s16_d_3_10 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 12 [15064537165030227067,953272536]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_11 : List (List Nat) := [[w16,w136,w2,w17],[w16,w14,w28,w47],[w14,w4,w136,w47],[w4,w136,w47,w2],[w4,w136,w47,w17],[w50,w4,w136,w2],[w88,w4,w136,w17],[w14,w28,w47,w40],[w14,w62,w4,w38],[w14,w4,w57],[w14,w124,w4,w47],[w124,w4,w47,w2],[w124,w4,w47],[w14,w4,w47,w57],[w49,w14,w62,w4],[w14,w137,w40,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_11 : LevelN true s16_T 3 s16_d_3_11 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 14 [13695248271213796939,639246288205051060]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_12 : List (List Nat) := [[w138,w4,w47,w17],[w98,w90,w14,w17],[w3,w28,w139,w47],[w63,w65,w2,w17],[w63,w65,w2],[w39,w23,w65,w17],[w50,w23,w65,w17],[w90,w65,w2,w17],[w70,w65,w2,w17],[w16,w65,w47,w17],[w140,w65,w2,w17],[w28,w65,w47,w2],[w50,w28,w65,w2],[w55,w4,w65,w17],[w49,w65,w111,w17],[w49,w55,w65,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_12 : LevelN true s16_T 3 s16_d_3_12 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 20 [2259542530322644751,9363767779446566777,49123878980396]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_13 : List (List Nat) := [[w55,w65,w2,w17],[w55,w65,w17],[w49,w66,w65,w2],[w67,w49,w65,w2],[w4,w66,w2,w141],[w4,w65,w53,w17],[w67,w142,w4,w2],[w4,w143,w65,w17],[w105,w65,w2,w17],[w50,w63,w12,w4],[w63,w12,w55,w4],[w4,w144,w2,w17],[w16,w145,w2,w17],[w16,w12,w28,w47],[w4,w145,w47,w2],[w50,w4,w145,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_13 : LevelN true s16_T 3 s16_d_3_13 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 19 [2293451648761443767,14463514917061083002,3048641329755570]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_14 : List (List Nat) := [[w146,w147,w4,w17],[w146,w4,w47,w2],[w3,w148,w2,w37],[w20,w149,w3,w17],[w63,w150,w3,w4],[w20,w3,w151,w17],[w152,w16,w3,w17],[w8,w105,w2,w17],[w63,w3,w2,w40],[w63,w3,w4,w143],[w9,w4,w93,w17],[w3,w55,w4,w37],[w3,w95,w2,w37],[w39,w16,w35,w17],[w71,w16,w35,w17],[w16,w3,w72,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_14 : LevelN true s16_T 3 s16_d_3_14 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 7 [17446683204480007565,17]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_15 : List (List Nat) := [[w16,w3,w69,w17],[w16,w3,w35,w73],[w16,w3,w70,w35],[w39,w16,w75,w17],[w39,w75,w3,w17],[w39,w75,w17],[w71,w16,w75,w17],[w75,w77,w3,w17],[w78,w16,w75,w17],[w79,w16,w75,w17],[w16,w74,w75,w3],[w16,w74,w3,w17],[w16,w74,w3],[w76,w16,w75,w3],[w110,w16,w3,w17],[w39,w110,w16,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_15 : LevelN true s16_T 3 s16_d_3_15 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 36 [18095305109115370189,2252348603684560321,3527221344212303069,3599518705069801715,11898477179157216031,15647]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_16 : List (List Nat) := [[w110,w16,w17],[w20,w39,w90,w17],[w20,w39,w70,w17],[w81,w16,w17],[w20,w71,w17,w73],[w82,w20,w71,w17],[w16,w80,w3,w17],[w20,w16,w153,w17],[w154,w16,w3,w17],[w20,w155,w16,w17],[w16,w45,w7,w17],[w39,w90,w28,w2],[w88,w39,w90,w4],[w4,w156,w2,w17],[w39,w49,w2,w73],[w39,w4,w47,w73]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_16 : LevelN true s16_T 3 s16_d_3_16 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 25 [17426640283739993359,15929779573570867040,13093059205936236303,20262009013]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_17 : List (List Nat) := [[w4,w34,w2,w17],[w39,w49,w70,w2],[w39,w4,w70,w47],[w16,w46,w2,w17],[w39,w16,w28,w47],[w88,w39,w16,w49],[w48,w16,w4,w17],[w82,w71,w28,w2],[w82,w88,w71,w4],[w16,w84,w2,w17],[w71,w2,w85,w17],[w71,w16,w28,w47],[w88,w71,w16,w49],[w86,w16,w4,w17],[w71,w87,w4,w17],[w3,w4,w157,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_17 : LevelN true s16_T 3 s16_d_3_17 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 23 [18383608995849657309,5405716410423626993,5718167387313078079,193329]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
def s16_d_3_18 : List (List Nat) := [[w16,w3,w158,w2],[w159,w16,w3,w4],[w160,w70,w2,w17],[w4,w70,w161,w17],[w16,w3,w47,w85],[w16,w49,w87,w3],[w162,w4,w2,w17],[w4,w163,w2,w17],[w147,w7,w123,w17],[w3,w56,w4,w17],[w64,w3,w2,w17],[w100,w103,w45,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3_18 : LevelN true s16_T 3 s16_d_3_18 := levelStep_fast (nl := 61) (nx := s16_x_2) (decHints s16_P 6 [17365052965374308431]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := ((((s16_d_3_0 ++ s16_d_3_1) ++ (s16_d_3_2 ++ s16_d_3_3)) ++ ((s16_d_3_4 ++ s16_d_3_5) ++ (s16_d_3_6 ++ (s16_d_3_7 ++ s16_d_3_8)))) ++ (((s16_d_3_9 ++ s16_d_3_10) ++ (s16_d_3_11 ++ (s16_d_3_12 ++ s16_d_3_13))) ++ ((s16_d_3_14 ++ s16_d_3_15) ++ (s16_d_3_16 ++ (s16_d_3_17 ++ s16_d_3_18)))))
set_option maxRecDepth 16384 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_3_0 s16_l_3_1) (LevelN_append s16_l_3_2 s16_l_3_3)) (LevelN_append (LevelN_append s16_l_3_4 s16_l_3_5) (LevelN_append s16_l_3_6 (LevelN_append s16_l_3_7 s16_l_3_8)))) (LevelN_append (LevelN_append (LevelN_append s16_l_3_9 s16_l_3_10) (LevelN_append s16_l_3_11 (LevelN_append s16_l_3_12 s16_l_3_13))) (LevelN_append (LevelN_append s16_l_3_14 s16_l_3_15) (LevelN_append s16_l_3_16 (LevelN_append s16_l_3_17 s16_l_3_18)))))
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_3 : 300 = s16_d_3.length := by decide +kernel
def s16_d_4_0 : List (List Nat) := [[w4,w45,w2,w17],[w13,w49,w2,w17],[w13,w4,w47,w2,w17],[w164,w3,w4,w2,w17],[w165,w3,w4,w2,w17],[w49,w89,w3,w2,w17],[w89,w3,w4,w47,w17],[w88,w89,w3,w4,w17],[w166,w3,w4,w2,w17],[w167,w3,w4,w2,w102],[w88,w167,w3,w4,w2],[w49,w3,w168,w2,w17],[w49,w0,w3,w2,w102],[w88,w49,w0,w3,w2],[w3,w4,w2,w169,w17],[w170,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_0 : LevelN true s16_T 4 s16_d_4_0 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 51 [4261121240397738786,2430285027649762412,15211472550374915249,15399121096867392512,52538304]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_1 : List (List Nat) := [[w103,w0,w3,w2,w17],[w171,w3,w4,w2,w17],[w0,w3,w105,w2,w17],[w172,w3,w4,w2,w17],[w1,w2,w19,w17,w38],[w4,w36,w19,w17],[w4,w7,w2,w17],[w4,w1,w47,w19,w17],[w4,w1,w2,w37,w17],[w4,w1,w2,w37],[w101,w4,w1,w2],[w39,w16,w4,w2,w17],[w90,w4,w1,w2,w17],[w4,w70,w1,w2,w17],[w16,w49,w1,w2,w17],[w16,w4,w36,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_1 : LevelN true s16_T 4 s16_d_4_1 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 77 [2084547031963734595,2271971411822531318,13990005108223017206,7060216074598129806,9804200988078810323,2033237278028200840,15481189183236731485,6849047]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_2 : List (List Nat) := [[w16,w4,w36,w17],[w16,w4,w1,w47,w17],[w88,w16,w4,w1,w17],[w4,w36,w2,w17,w38],[w88,w4,w1,w2,w38],[w4,w1,w93,w2,w17],[w55,w4,w1,w2,w17],[w49,w4,w36,w2,w17],[w49,w4,w1,w2,w102],[w88,w49,w4,w1,w2],[w4,w36,w7,w2,w17],[w39,w4,w36,w2,w17],[w4,w96,w36,w2,w17],[w4,w36,w2,w17,w42],[w97,w4,w36,w2,w17],[w43,w4,w36,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_2 : LevelN true s16_T 4 s16_d_4_2 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 73 [7883182785804706408,3277350825513058331,1138478116042162422,4289065942404538828,1220476531063459693,11251875269995101531,14120721006397838065,17881594459271134735,64642]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_3 : List (List Nat) := [[w4,w36,w47,w2,w17],[w4,w36,w47,w17],[w50,w4,w36,w2,w17],[w88,w4,w36,w17],[w4,w1,w2,w40,w17],[w1,w47,w2,w40,w17],[w1,w2,w40,w17],[w98,w1,w47,w2,w17],[w103,w4,w1,w2,w17],[w103,w1,w2,w17],[w4,w94,w2,w17],[w4,w105,w1,w2,w17],[w4,w99,w1,w2,w17],[w4,w92,w2,w17],[w3,w4,w45,w19,w17],[w16,w3,w4,w45,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_3 : LevelN true s16_T 4 s16_d_4_3 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 95 [17879273966762755725,8282723023251386257,7748962721611876604,2283060762425167672,1279524906498575368,17422897523877593537,1769836044937798034,9870626082531300337,18434974356223234692,36983720649232]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_4 : List (List Nat) := [[w3,w28,w45,w2,w17],[w49,w3,w45,w2,w17],[w3,w4,w113,w2,w17],[w52,w3,w4,w2,w17],[w3,w4,w45,w17,w102],[w50,w3,w4,w45,w17],[w3,w4,w108,w2,w38],[w49,w3,w4,w108,w2],[w109,w3,w4,w2,w17],[w3,w4,w108,w47,w2],[w50,w3,w4,w108,w2],[w13,w3,w4,w2,w37],[w101,w13,w3,w4,w2],[w13,w3,w28,w47,w2],[w50,w13,w3,w28,w2],[w13,w49,w3,w2,w102]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_4 : LevelN true s16_T 4 s16_d_4_4 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 41 [2427442347627044528,1282138241928256689,1950405126852239309,17359901360945057041,597799051709729]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_5 : List (List Nat) := [[w88,w13,w49,w3,w2],[w3,w4,w2,w173,w17],[w3,w4,w104,w2,w17],[w13,w103,w3,w2,w17],[w174,w3,w4,w2,w17],[w13,w3,w105,w2,w17],[w119,w3,w4,w2,w17],[w39,w28,w2,w17],[w39,w4,w2,w17,w38],[w39,w49,w4,w2,w17],[w39,w49,w2,w17],[w39,w4,w47,w2,w17],[w39,w4,w47,w17],[w50,w39,w4,w2,w17],[w88,w39,w4,w17],[w13,w16,w4,w5,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_5 : LevelN true s16_T 4 s16_d_4_5 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 87 [13399338231055236284,153158805208821792,13150154805155711794,16284206195753820403,12974698113399733115,6580029963665588451,13745464491860024667,5833485463426740705,14644896245599375155,17663084722246073919,32313957696]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_6 : List (List Nat) := [[w13,w28,w2,w5,w17],[w13,w49,w2,w5,w17],[w50,w13,w4,w5,w17],[w13,w4,w2,w106,w17],[w4,w45,w2,w17,w107],[w4,w45,w108,w2,w17],[w13,w4,w45,w19,w17],[w13,w16,w4,w45,w17],[w13,w28,w45,w2,w17],[w13,w49,w45,w2,w17],[w13,w4,w113,w2,w17],[w13,w52,w4,w2,w17],[w13,w4,w45,w17,w102],[w50,w13,w4,w45,w17],[w4,w45,w65,w2,w17],[w4,w45,w19,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_6 : LevelN true s16_T 4 s16_d_4_6 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 70 [5023418986614717231,2251784389143842651,14553103988050688455,2447125976387482435,5714117105599970992,6120696444142421749,10021194289879385841,17541861737106832431,936180310838]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_7 : List (List Nat) := [[w16,w4,w45,w2,w17],[w16,w4,w45,w17],[w28,w45,w2,w17],[w4,w45,w2,w17,w38],[w49,w4,w45,w2,w17],[w49,w45,w2,w17],[w4,w113,w45,w2,w17],[w4,w45,w2,w17,w112],[w115,w4,w45,w2,w17],[w52,w4,w45,w2,w17],[w4,w45,w47,w2,w17],[w4,w45,w17,w102],[w50,w4,w45,w2,w17],[w50,w4,w45,w17],[w13,w49,w4,w2,w107],[w13,w49,w2,w107]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_7 : LevelN true s16_T 4 s16_d_4_7 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 113 [8315044284161254162,10035980310634461007,4085762585427228751,18108924586941332047,6627608286499403606,12617737010979557259,13923072514133846512,18212450322783154041,3390800518728003370,18387969882378795197,9581131076812927846,15217971797388397363,17302318557921867962,8018012919326587683,7]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_8 : List (List Nat) := [[w13,w4,w47,w2,w107],[w13,w4,w53,w2,w17],[w13,w4,w53,w17],[w116,w13,w4,w17],[w13,w28,w108,w2,w17],[w13,w4,w108,w2,w38],[w13,w49,w4,w108,w2],[w13,w49,w108,w2,w17],[w13,w49,w108,w2],[w109,w13,w4,w2,w17],[w13,w4,w108,w47,w2],[w50,w13,w4,w108,w2],[w13,w49,w2,w19,w17],[w13,w4,w47,w19,w17],[w13,w4,w2,w37,w17],[w13,w4,w2,w37]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_8 : LevelN true s16_T 4 s16_d_4_8 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 78 [13813015248486244785,17602542474124081905,1005343166011208739,10876232974610968866,13932829931147080772,3453400108712021768,12916142631580023628,11665348687032240641,2927]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_9 : List (List Nat) := [[w101,w13,w4,w2],[w13,w90,w4,w2,w17],[w13,w4,w70,w2,w17],[w13,w16,w49,w2,w17],[w13,w16,w4,w47,w17],[w88,w13,w16,w4,w17],[w13,w51,w2,w17],[w13,w28,w47,w2,w17],[w13,w28,w47,w2],[w50,w13,w28,w2],[w88,w13,w28,w2,w17],[w88,w13,w4,w2,w38],[w13,w4,w93,w2,w17],[w13,w55,w4,w2,w17],[w13,w49,w4,w2,w102],[w88,w13,w49,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_9 : LevelN true s16_T 4 s16_d_4_9 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 92 [11474995050397516612,3985469358222749613,5402630820356899828,8064798711500586800,16497866309739278888,16881455973487672010,18157663003848950849,17964723623452343583,2282603026570734426,13433961319920367029,17298131601316631290,88038208]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_10 : List (List Nat) := [[w13,w49,w118,w2,w17],[w13,w90,w49,w2,w17],[w13,w49,w2,w111,w17],[w121,w13,w49,w2,w17],[w13,w49,w55,w2,w17],[w13,w49,w47,w2,w17],[w13,w49,w2,w102],[w88,w13,w49,w2,w17],[w88,w13,w49,w2],[w13,w4,w2,w173,w17],[w13,w4,w2,w40,w17],[w13,w4,w104,w2,w17],[w4,w104,w2,w17],[w13,w103,w4,w2,w17],[w13,w103,w2,w17],[w13,w174,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_10 : LevelN true s16_T 4 s16_d_4_10 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 101 [5737690670668803876,4295031458616487755,336386741044114239,6559194776775750239,16134723958694235215,12731921637183541152,6582885027102870995,17358480515849274368,2358183182616026917,17647060795527411631,2527355162382690829,2540046885204210562,0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_11 : List (List Nat) := [[w13,w4,w105,w2,w17],[w13,w105,w2,w17],[w13,w119,w4,w2,w17],[w119,w4,w2,w17],[w13,w4,w99,w2,w17],[w3,w23,w7,w2,w17],[w16,w3,w7,w2,w17],[w3,w7,w2,w17,w38],[w29,w3,w7,w2,w17],[w3,w4,w59,w2,w17],[w131,w3,w4,w2,w17],[w3,w4,w7,w47,w17],[w88,w3,w4,w7,w17],[w3,w4,w126,w2,w17],[w127,w3,w4,w2,w38],[w49,w127,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_11 : LevelN true s16_T 4 s16_d_4_11 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 72 [17316183277539340607,4901054109123100454,14637291485636899931,17653388550805074225,17794023991786123487,9158068403577098273,9158944207695326898,16624688959834946]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_12 : List (List Nat) := [[w127,w3,w4,w47,w2],[w50,w127,w3,w4,w2],[w14,w3,w4,w2,w122],[w63,w14,w3,w4,w2],[w3,w4,w136,w2,w17],[w14,w3,w28,w4,w47],[w175,w3,w4,w2,w17],[w88,w14,w3,w4,w38],[w14,w3,w4,w93,w17],[w124,w3,w4,w2,w17],[w14,w3,w4,w123,w17],[w29,w14,w3,w4,w47],[w3,w176,w4,w2,w17],[w88,w49,w14,w3,w4],[w4,w7,w2,w17,w125],[w127,w4,w7,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_12 : LevelN true s16_T 4 s16_d_4_12 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 52 [12614423685658385170,1928871874786976728,11677253433937097599,17545913037969947055,17848024553302651175,7397998619861770083,14481603320]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_13 : List (List Nat) := [[w14,w23,w7,w2,w17],[w16,w14,w7,w2,w17],[w14,w7,w2,w17,w38],[w29,w14,w7,w2,w17],[w14,w4,w59,w2,w17],[w131,w14,w4,w2,w17],[w14,w4,w7,w47,w17],[w88,w14,w4,w7,w17],[w23,w7,w2,w17],[w16,w4,w7,w2,w17],[w16,w7,w2,w17],[w4,w7,w2,w17,w38],[w7,w2,w17,w38],[w29,w7,w2,w17],[w49,w4,w7,w2,w17],[w4,w59,w7,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_13 : LevelN true s16_T 4 s16_d_4_13 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 96 [17373672931167782897,16967301150406967109,10095728444741193206,5043102188230407007,2406705573283678963,17775980097642239590,13510669687749765235,9165660581828997399,7404477985994106812,17851617442499888118,18353884128686799733,2516484023]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_14 : List (List Nat) := [[w4,w7,w2,w17,w128],[w130,w4,w7,w2,w17],[w131,w4,w7,w2,w17],[w4,w7,w47,w2,w17],[w4,w7,w47,w17],[w50,w4,w7,w2,w17],[w88,w4,w7,w17],[w14,w132,w4,w2,w17],[w16,w61,w14,w2,w17],[w61,w14,w2,w17,w38],[w61,w14,w4,w47,w17],[w88,w61,w14,w4,w17],[w49,w14,w4,w2,w125],[w14,w133,w2,w17],[w58,w14,w4,w2,w17],[w58,w14,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_14 : LevelN true s16_T 4 s16_d_4_14 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 89 [13740308089799177791,18424010205965581047,1953303012645795575,8884330254337699983,17040328517265782623,17850439108967721083,8895596346734508850,10308260074501070651,820694883395120002,12938608314981804902,4263769425418588850,3803427887]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_15 : List (List Nat) := [[w14,w4,w47,w2,w125],[w14,w4,w47,w125],[w14,w4,w126,w2,w17],[w88,w127,w14,w4,w17],[w127,w14,w4,w2,w38],[w49,w127,w14,w4,w2],[w127,w14,w4,w47,w2],[w127,w14,w4,w47,w17],[w127,w14,w4,w47],[w50,w127,w14,w4,w2],[w14,w4,w2,w122],[w63,w14,w4,w2,w17],[w63,w14,w4,w2],[w49,w14,w23,w2,w17],[w14,w23,w4,w47,w17],[w90,w14,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_15 : LevelN true s16_T 4 s16_d_4_15 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 81 [4103540890066466289,4161795532991179595,1994861311281729010,5490471939727234239,17517677961538116395,16076462759098653493,8696281924865882144,818512415585002166,7713306320117906790,3179070176045851]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_16 : List (List Nat) := [[w14,w4,w70,w2,w17],[w16,w14,w28,w2,w17],[w16,w49,w14,w2,w17],[w16,w14,w4,w47,w17],[w14,w4,w136,w2,w17],[w4,w136,w2,w17],[w140,w14,w4,w2,w17],[w49,w14,w4,w2,w17],[w14,w28,w4,w47,w2],[w14,w28,w4,w47,w17],[w14,w28,w4,w47],[w50,w14,w28,w4,w2],[w88,w14,w28,w4,w17],[w175,w14,w4,w2,w17],[w88,w14,w4,w38],[w14,w4,w93,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_16 : LevelN true s16_T 4 s16_d_4_16 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 93 [4350255960750502301,8356023575117869883,16938433745411032566,13694868288666233846,12948440190498502847,14264222947383053808,13240384078386149567,3840245853914317540,2296288204593347263,12907525575813100733,17433679537002974717,839346419922468677,941326368555]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_17 : List (List Nat) := [[w14,w4,w93,w17],[w14,w124,w4,w2,w17],[w124,w4,w2,w17],[w14,w4,w123,w2,w17],[w14,w4,w123,w17],[w29,w14,w4,w47,w2],[w29,w14,w4,w47],[w14,w176,w4,w2,w17],[w14,w55,w4,w2,w17],[w49,w14,w4,w47,w17],[w88,w49,w14,w4,w17],[w88,w49,w14,w4],[w14,w4,w2,w40,w17],[w14,w4,w47,w135,w17],[w14,w137,w4,w47,w17],[w14,w4,w47,w40,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_17 : LevelN true s16_T 4 s16_d_4_17 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 107 [3108074125057848703,12876269298791003327,7066635939352731453,17488586620292178143,9183429249748127501,1957771860467146598,13784351825387785715,17721909923627863547,5425559870008925965,13046729533078315231,823892585045212624,4682556551086156555,1962921505477621263,5256183120490532338,13104256642789735615,4]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_18 : List (List Nat) := [[w98,w14,w4,w47,w17],[w90,w14,w4,w47,w17],[w14,w4,w105,w2,w17],[w14,w4,w47,w17],[w14,w62,w4,w17],[w3,w28,w139,w2,w17],[w49,w3,w139,w2,w17],[w3,w4,w177,w2,w17],[w178,w3,w4,w2,w17],[w3,w4,w139,w47,w17],[w3,w4,w2,w179,w17],[w3,w28,w4,w2,w180],[w29,w3,w4,w2,w180],[w3,w4,w181,w2,w17],[w11,w3,w28,w4,w47],[w3,w4,w2,w182,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_18 : LevelN true s16_T 4 s16_d_4_18 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 55 [17929075630611689695,3967402836099025883,16378267049654361068,17447473683200801969,12820611342631112461,17001565453630222515,13784131885848244508,2766]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_19 : List (List Nat) := [[w11,w3,w4,w93,w17],[w183,w3,w4,w2,w17],[w11,w3,w4,w123,w17],[w29,w11,w3,w4,w47],[w184,w3,w4,w2,w17],[w3,w4,w47,w185,w17],[w23,w65,w2,w17],[w16,w4,w65,w2,w17],[w16,w65,w2,w17],[w28,w65,w2,w17],[w4,w65,w2,w17,w38],[w49,w4,w65,w2,w17],[w49,w65,w2,w17],[w39,w4,w65,w2,w17],[w4,w66,w65,w2,w17],[w4,w65,w2,w17,w141]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_19 : LevelN true s16_T 4 s16_d_4_19 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 76 [11489539494783226411,14919858152508191610,2825748109138852851,2086122037840180082,10333398787433836403,2483520736497507831,2159196605249354047,2158269614285512576,18156479282061369248,17995260271041311345,49181]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_20 : List (List Nat) := [[w67,w4,w65,w2,w17],[w142,w4,w65,w2,w17],[w4,w65,w47,w2,w17],[w50,w4,w65,w2,w17],[w12,w4,w2,w122],[w63,w12,w4,w2,w17],[w63,w12,w4,w2],[w49,w12,w23,w2,w17],[w50,w12,w23,w4,w17],[w90,w12,w4,w2,w17],[w12,w4,w70,w2,w17],[w16,w12,w28,w2,w17],[w16,w49,w12,w2,w17],[w16,w12,w4,w47,w17],[w4,w145,w2,w17],[w140,w12,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_20 : LevelN true s16_T 4 s16_d_4_20 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 82 [2160322507035243378,9079784546143255776,80486139044886847,8590814209354173943,846410591320369327,14919852984479299727,3173731982269365623,4552204127269085067,4692177017274043641,2087166687235516659,1258546217829443831,202400785298231775]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_21 : List (List Nat) := [[w12,w28,w4,w47,w2],[w50,w12,w28,w4,w2],[w12,w4,w93,w2,w17],[w146,w4,w2,w17],[w12,w4,w123,w2,w17],[w12,w4,w123,w17],[w29,w12,w4,w47,w2],[w49,w12,w4,w111,w17],[w49,w12,w55,w4,w17],[w12,w55,w4,w2,w17],[w12,w55,w4,w17],[w12,w4,w2,w40,w17],[w12,w4,w105,w2,w17],[w3,w148,w2,w19,w17],[w20,w3,w148,w2,w17],[w3,w28,w148,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_21 : LevelN true s16_T 4 s16_d_4_21 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 71 [840188835982086623,8267152338326065631,17710255004920541474,8507712520077480221,16081311097903243100,9231806398599083521,134893527163252919,2066498676417749705,1287766380174712307,4212887322]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_22 : List (List Nat) := [[w49,w3,w148,w2,w17],[w3,w4,w186,w2,w17],[w149,w3,w4,w2,w17],[w3,w4,w187,w2,w17],[w150,w3,w23,w4,w17],[w20,w150,w3,w4,w17],[w150,w3,w4,w47,w17],[w88,w150,w3,w4,w17],[w3,w4,w188,w2,w17],[w63,w189,w3,w4,w2],[w190,w3,w4,w2,w17],[w189,w3,w4,w2,w37],[w3,w191,w4,w2,w17],[w20,w16,w189,w3,w17],[w3,w151,w4,w2,w17],[w3,w23,w192,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_22 : LevelN true s16_T 4 s16_d_4_22 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 34 [1287768989584458018,12826957685096943388,2497828593657257456,2094700637634499039,4]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_23 : List (List Nat) := [[w16,w3,w192,w2,w17],[w3,w193,w4,w2,w17],[w194,w3,w4,w2,w17],[w3,w4,w2,w195,w17],[w3,w4,w196,w19,w17],[w16,w3,w4,w196,w17],[w3,w197,w4,w2,w17],[w198,w63,w3,w4,w2],[w3,w4,w2,w199,w17],[w198,w3,w4,w2,w37],[w152,w3,w4,w2,w17],[w198,w20,w16,w3,w17],[w200,w3,w4,w2,w17],[w8,w49,w2,w17],[w8,w4,w47,w2,w17],[w50,w8,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_23 : LevelN true s16_T 4 s16_d_4_23 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 37 [90408563904357137,16221400785569914912,11652419378523386384,736772428255]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_24 : List (List Nat) := [[w90,w3,w4,w2,w17],[w3,w4,w70,w2,w17],[w16,w49,w3,w2,w17],[w16,w3,w4,w47,w17],[w3,w55,w4,w2,w17],[w63,w3,w4,w47,w2],[w50,w63,w3,w4,w2],[w201,w63,w3,w4,w2],[w63,w202,w3,w4,w2],[w90,w63,w3,w4,w2],[w63,w3,w55,w4,w2],[w49,w3,w2,w203,w17],[w3,w23,w2,w40,w17],[w3,w23,w105,w2,w17],[w9,w4,w2,w17,w38],[w49,w9,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_24 : LevelN true s16_T 4 s16_d_4_24 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 34 [200973249523462930,2440682206038804722,6409115507915475185,16130622069890038927,188428833]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_25 : List (List Nat) := [[w9,w4,w47,w17],[w3,w4,w93,w19,w17],[w3,w4,w2,w37,w38],[w3,w4,w2,w40,w17],[w3,w55,w4,w19,w17],[w49,w3,w4,w2,w37],[w204,w3,w4,w47,w17],[w205,w3,w4,w2,w37],[w206,w3,w4,w2,w37],[w3,w4,w2,w37,w40],[w90,w3,w4,w2,w37],[w16,w3,w35,w17],[w16,w75,w3,w17],[w20,w39,w16,w3,w17],[w20,w39,w16,w17],[w20,w71,w16,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_25 : LevelN true s16_T 4 s16_d_4_25 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 70 [4765335292134235116,10365298616963374317,17946743505481318189,17735702351345053656,2440830180417040925,2440882956991929866,224616077393534461,17524032966994506207,3593675643652358941,3593710819097058806,5917153569206030136,3593623461377406749,3591094996652121979,906741166559]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_26 : List (List Nat) := [[w20,w16,w77,w3,w17],[w20,w90,w16,w3,w17],[w20,w16,w3,w17,w73],[w82,w20,w16,w3,w17],[w20,w16,w3,w70,w17],[w39,w16,w7,w2,w17],[w39,w16,w4,w45,w17],[w39,w90,w4,w2,w17],[w39,w4,w2,w17,w73],[w82,w39,w4,w2,w17],[w39,w4,w70,w2,w17],[w39,w16,w28,w2,w17],[w39,w16,w49,w2,w17],[w39,w16,w4,w47,w17],[w88,w39,w16,w4,w17],[w71,w90,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_26 : LevelN true s16_T 4 s16_d_4_26 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 74 [18343071336525406687,18172551652638233117,15212590751253732771,14924358493369486576,11522726934508309751,3023395153222769136,13236940707566571318,4125824994028822008,17512800978975998431,17551686575660158892,17772362988274532153,17554778426500571052,740056467]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_27 : List (List Nat) := [[w71,w4,w2,w17,w73],[w82,w71,w4,w2,w17],[w71,w4,w70,w2,w17],[w71,w16,w28,w2,w17],[w71,w16,w49,w2,w17],[w71,w16,w4,w47,w17],[w88,w71,w16,w4,w17],[w16,w3,w2,w40,w17],[w16,w3,w55,w4,w17],[w90,w3,w4,w2,w73],[w90,w3,w4,w70,w2],[w90,w16,w3,w28,w2],[w88,w90,w16,w3,w4],[w90,w3,w2,w40,w17],[w90,w3,w55,w4,w17],[w16,w153,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_27 : LevelN true s16_T 4 s16_d_4_27 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 59 [3593723807081710047,4746526807936998909,16126534936264351989,15922624726394961729,17677155521182945051,2435831383918601501,8439176910619819440,2422896607484685106,10744338]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_28 : List (List Nat) := [[w16,w49,w3,w2,w73],[w16,w3,w4,w47,w73],[w16,w3,w105,w2,w17],[w16,w3,w4,w93,w17],[w82,w3,w4,w70,w2],[w82,w16,w3,w28,w2],[w82,w88,w16,w3,w4],[w155,w16,w4,w2,w17],[w16,w49,w3,w70,w2],[w16,w3,w4,w70,w47],[w4,w70,w207,w2,w17],[w155,w4,w70,w2,w17],[w3,w4,w70,w2,w38],[w49,w3,w4,w70,w2],[w3,w4,w70,w47,w2],[w50,w3,w4,w70,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_28 : LevelN true s16_T 4 s16_d_4_28 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 42 [16116640389906952863,11539083210213357905,17590491169219367391,2431093535803563947,4746525263057637240,4551500259898023850,11692276]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_29 : List (List Nat) := [[w16,w3,w2,w85,w17],[w16,w3,w28,w47,w2],[w16,w3,w28,w47,w17],[w16,w3,w28,w47],[w50,w16,w3,w28,w2],[w88,w16,w3,w28,w17],[w88,w16,w3,w4,w38],[w88,w16,w49,w3,w4],[w16,w49,w3,w111,w17],[w16,w49,w3,w55,w17],[w16,w49,w3,w47,w17],[w88,w16,w49,w3,w17],[w88,w16,w49,w3],[w16,w3,w47,w40,w17],[w98,w16,w3,w47,w17],[w16,w87,w3,w4,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_29 : LevelN true s16_T 4 s16_d_4_29 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 77 [14263479721581808847,12442584029024434831,5380765675910984735,16283331603089536426,9025477539079888907,13402801500136342847,12685885743781761792,14830178732389384416,2157231170217433867,213]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_30 : List (List Nat) := [[w4,w208,w2,w17],[w209,w4,w47,w2,w17],[w88,w209,w4,w2,w17],[w210,w140,w4,w2,w17],[w211,w140,w4,w2,w17],[w140,w3,w4,w47,w17],[w88,w140,w3,w4,w17],[w3,w28,w2,w40,w17],[w3,w28,w47,w2,w40],[w3,w4,w44,w2],[w212,w28,w4,w2,w17],[w3,w28,w99,w2,w17],[w3,w4,w57,w2],[w213,w4,w2,w17],[w147,w4,w123,w2,w17],[w214,w4,w123,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_30 : LevelN true s16_T 4 s16_d_4_30 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 61 [5899464323026220834,12691625529052416798,12331412934519157196,16072128032482049135,18281095684506197841,1234631345546403597,418533078471]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_31 : List (List Nat) := [[w147,w3,w4,w123,w17],[w147,w4,w123,w17],[w215,w3,w4,w123,w17],[w214,w4,w123,w17],[w3,w4,w47,w57,w2],[w49,w3,w4,w216,w17],[w49,w3,w4,w143,w17],[w49,w3,w2,w40,w17],[w90,w3,w4,w111,w17],[w49,w217,w4,w2,w17],[w49,w218,w4,w2,w17],[w49,w3,w99,w2,w17],[w121,w3,w55,w4,w17],[w88,w49,w3,w55,w4],[w3,w55,w4,w47,w17],[w88,w3,w55,w4,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_31 : LevelN true s16_T 4 s16_d_4_31 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 45 [7347066567993000319,8605448369122205542,4266139260589403743,12972039704368361772,10310461325413917616,3033360438781]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_32 : List (List Nat) := [[w49,w3,w4,w44,w2],[w49,w212,w4,w2,w17],[w3,w95,w47,w2,w17],[w219,w3,w47,w2,w17],[w220,w4,w47,w2,w17],[w3,w137,w2,w40,w17],[w221,w4,w47,w2,w17],[w98,w90,w3,w2,w17],[w4,w222,w2,w17],[w100,w103,w4,w2,w17],[w223,w103,w4,w2,w17],[w100,w103,w3,w2,w17],[w100,w103,w2,w17],[w223,w103,w2,w17],[w103,w224,w3,w2,w17],[w4,w225,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_32 : LevelN true s16_T 4 s16_d_4_32 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 56 [1016425673087651316,11654347329602633500,2952991440771375583,4824532854961672952,3766402314787484472,8901383599933633583,8827]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_d_4_33 : List (List Nat) := [[w4,w99,w226,w2,w17],[w227,w4,w99,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_4_33 : LevelN true s16_T 4 s16_d_4_33 := levelStep_fast (nl := 300) (nx := s16_x_3) (decHints s16_P 5 [42606355]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_4 : List (List Nat) := (((((s16_d_4_0 ++ s16_d_4_1) ++ (s16_d_4_2 ++ s16_d_4_3)) ++ ((s16_d_4_4 ++ s16_d_4_5) ++ (s16_d_4_6 ++ s16_d_4_7))) ++ (((s16_d_4_8 ++ s16_d_4_9) ++ (s16_d_4_10 ++ s16_d_4_11)) ++ ((s16_d_4_12 ++ s16_d_4_13) ++ (s16_d_4_14 ++ (s16_d_4_15 ++ s16_d_4_16))))) ++ ((((s16_d_4_17 ++ s16_d_4_18) ++ (s16_d_4_19 ++ s16_d_4_20)) ++ ((s16_d_4_21 ++ s16_d_4_22) ++ (s16_d_4_23 ++ s16_d_4_24))) ++ (((s16_d_4_25 ++ s16_d_4_26) ++ (s16_d_4_27 ++ s16_d_4_28)) ++ ((s16_d_4_29 ++ s16_d_4_30) ++ (s16_d_4_31 ++ (s16_d_4_32 ++ s16_d_4_33))))))
set_option maxRecDepth 16384 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_4_0 s16_l_4_1) (LevelN_append s16_l_4_2 s16_l_4_3)) (LevelN_append (LevelN_append s16_l_4_4 s16_l_4_5) (LevelN_append s16_l_4_6 s16_l_4_7))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_8 s16_l_4_9) (LevelN_append s16_l_4_10 s16_l_4_11)) (LevelN_append (LevelN_append s16_l_4_12 s16_l_4_13) (LevelN_append s16_l_4_14 (LevelN_append s16_l_4_15 s16_l_4_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s16_l_4_17 s16_l_4_18) (LevelN_append s16_l_4_19 s16_l_4_20)) (LevelN_append (LevelN_append s16_l_4_21 s16_l_4_22) (LevelN_append s16_l_4_23 s16_l_4_24))) (LevelN_append (LevelN_append (LevelN_append s16_l_4_25 s16_l_4_26) (LevelN_append s16_l_4_27 s16_l_4_28)) (LevelN_append (LevelN_append s16_l_4_29 s16_l_4_30) (LevelN_append s16_l_4_31 (LevelN_append s16_l_4_32 s16_l_4_33))))))
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 530 = s16_d_4.length := by decide +kernel
def s16_d_5_0 : List (List Nat) := [[w13,w4,w2,w17],[w89,w3,w4,w2,w17],[w167,w3,w4,w2,w17],[w49,w0,w3,w2,w17],[w0,w3,w4,w47,w2,w17],[w0,w3,w4,w2,w17,w102],[w50,w0,w3,w4,w2,w17],[w88,w0,w3,w4,w2,w17],[w4,w1,w2,w19,w17],[w16,w4,w1,w2,w17],[w4,w1,w2,w17,w38],[w49,w4,w1,w2,w17],[w4,w36,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_0 : LevelN true s16_T 5 s16_d_5_0 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 269 [967713037625463330,149229781447295789,2166237121343193120,2458622414984052923,1288188867833364513,2351150719563731355,4252631631786606594,6832155180322876827,7129251387252258831,18231895038113115425,17019967224362871616,576470375140651513,9856269688219107576,4578156342660960957,18160915237036389116,13815020605611422225,13267356047161487615,4585222679324234235,18424502250560764941,16118966069434793122,2454737776746693116,980377348707224987,1052472252860236272,3600272901405801247,3416314096282302561,2292882099862118250,15587231268168749566,13]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_1 : List (List Nat) := [[w4,w1,w47,w2,w17],[w4,w1,w2,w17,w102],[w50,w4,w1,w2,w17],[w88,w4,w1,w2,w17],[w3,w4,w45,w2,w17],[w3,w4,w108,w2,w17],[w13,w3,w4,w2,w19,w17],[w13,w16,w3,w4,w2,w17],[w13,w3,w28,w2,w17],[w13,w3,w4,w2,w17,w38],[w13,w49,w3,w4,w2,w17],[w13,w49,w3,w2,w17],[w13,w3,w4,w47,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_1 : LevelN true s16_T 5 s16_d_5_1 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 308 [17357989034238962477,2790729973004554418,12819131366695678571,18130710329771458767,10322126234397969183,10356071495944341976,2453353151219633182,18427235183488662284,211945748232539216,9839414436847323144,5530979844571317099,2379899249022111192,11245823694305624323,14047658662103357889,501101664439435103,2310419184597004655,17748439978587987393,17820481878314274614,2387343351402001222,2030932194654913776,17725799706741420322,14897290398260011076,15202550607195164349,4260723264606790900,698077876107944225,4270806283931786016,266321175053548356,17993080876115276720,12805228108434468788,17415897024778686353,164]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_2 : List (List Nat) := [[w13,w3,w4,w2,w17,w102],[w50,w13,w3,w4,w2,w17],[w88,w13,w3,w4,w2,w17],[w39,w4,w2,w17],[w13,w4,w2,w5,w17],[w13,w4,w45,w2,w17],[w4,w45,w2,w17],[w13,w4,w2,w17,w107],[w13,w4,w108,w2,w17],[w13,w4,w2,w19,w17],[w13,w16,w4,w2,w17],[w13,w28,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_2 : LevelN true s16_T 5 s16_d_5_2 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 306 [2387362974302017267,2454814392732027727,17349113995664038641,14108390190933012946,1639622324161297588,17731514162603046430,3620666772148350962,8013807073610964303,8012212078078198279,3535661728870427897,8007435544934412561,5642747871758337019,3663387317066792180,8097459983424385692,1231645600703182511,17343608430073389279,9158052796596951821,4905578992995643698,2603116046469838836,3763513169656366655,1386849328279173876,17499897574770872596,5721811778580807477,10145194335243072318,2387244145484165936,4539722914478546979,4287219288807830327,18428935471545589697,17293875757792378742,18266351612081423410,18316116653542629251,6864870576633146170,9170602038731292163,38398]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_3 : List (List Nat) := [[w13,w4,w2,w17,w38],[w13,w49,w4,w2,w17],[w13,w49,w2,w17],[w13,w4,w47,w2,w17],[w13,w4,w2,w17,w102],[w50,w13,w4,w2,w17],[w88,w13,w4,w2,w17],[w3,w4,w7,w2,w17],[w127,w3,w4,w2,w17],[w14,w3,w23,w4,w2,w17],[w16,w14,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_3 : LevelN true s16_T 5 s16_d_5_3 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 317 [1302806110961594428,18086085846536290306,18387926463988892483,17524402270428692261,4611923445661302795,2941096001319960320,12626834373249542580,9176071712150354676,720287395945462,7727036488970357599,4547479973003129195,612318023077532656,6892828996924277951,3765910083615753719,3544623125313566877,5728372331147824625,3859362500185359247,13781037300709596724,13890001561859704310,2878221665575052272,4842571262363159284,17298664535077928753,17567280743790609291,10370375280101635028,1783729137559481328,9323033045362611729,16000710139745933505,17437973976095390143,16086591768887566093,17356592662010664176,13912957432765660149,18212397523779275796,16000711210471231245,6625041256462553616,412934507082088993]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_4 : List (List Nat) := [[w14,w3,w28,w4,w2,w17],[w14,w3,w4,w2,w17,w38],[w29,w14,w3,w4,w2,w17],[w49,w14,w3,w4,w2,w17],[w14,w3,w4,w47,w2,w17],[w14,w3,w4,w47,w17],[w50,w14,w3,w4,w2,w17],[w88,w14,w3,w4,w17],[w14,w4,w7,w2,w17],[w4,w7,w2,w17],[w61,w14,w4,w2,w17],[w14,w4,w2,w17,w125],[w127,w14,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_4 : LevelN true s16_T 5 s16_d_5_4 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 294 [7066744506591153648,17356662596383530219,17443026086284694550,1306343083391111059,8715079910002994421,12687239503312592369,2395063652064214931,1975709289549789473,12833920892244440427,1975702665452790822,12804414483110959979,2399388977400820150,15351887071271854354,17523987509147749433,5533601003071033101,16230121207403072715,16075037977650225506,17942868131771913985,2157843431271931933,16149342023301409728,7494304197607621087,1287802023212284047,7503576838941871972,2159495672697320076,10093094225476444049,2004504332200645087,7057455034193294113,16096183788231880977,1860292318387040801,13133092391583034142,3126094034474507762,13340188948315972063,12760152613814215346,5507059979353191954,8078878367582843682,18168047636210338833,16136993392149123613,6386937098289]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_5 : List (List Nat) := [[w14,w23,w4,w2,w17],[w16,w14,w4,w2,w17],[w14,w28,w4,w2,w17],[w14,w4,w2,w17,w38],[w29,w14,w4,w2,w17],[w49,w14,w4,w2,w17],[w14,w4,w47,w2,w17],[w14,w4,w47,w17],[w50,w14,w4,w2,w17],[w88,w14,w4,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_5 : LevelN true s16_T 5 s16_d_5_5 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 313 [16098118925885187617,3127281770341752849,3593647231445643743,3593682415817806692,7364249794561309782,134970678493492943,13527626906661259513,12906753100667500086,1593484678821699349,3919958850185115238,13180055493581938163,11496836417269397090,16082668703927179760,12953409304468321297,7296358142701608434,3160135144127510059,3114311569091916447,2159829923968471731,2158971559800301220,10334355827949490100,12943111572903097962,17590480887301283314,17525422784272728543,17506536364395161276,2440742219569280623,17489213961085853181,10325061586897278237,17640436373295006715,3593710835189867037,4174909283611047254,16076536971105875243,2157575084923813377,12856399408360528674,18384220463411622577,16101808986505806621,3138155511302453329,1537158066380857131,17666322515667935522,868108398009201621,3687088041634160427,6869488425878025557,18212013596636740797,11483330994488840148,20825640012477105]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_6 : List (List Nat) := [[w14,w4,w2,w17],[w3,w4,w139,w2,w17],[w3,w4,w2,w180,w17],[w11,w3,w28,w4,w2,w17],[w11,w3,w4,w2,w17,w38],[w29,w11,w3,w4,w2,w17],[w11,w49,w3,w4,w2,w17],[w11,w3,w4,w47,w17],[w4,w65,w2,w17],[w12,w23,w4,w2,w17],[w16,w12,w4,w2,w17],[w12,w28,w4,w2,w17],[w12,w4,w2,w17,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_6 : LevelN true s16_T 5 s16_d_5_6 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 287 [3702487905375206673,6004377979209526117,12763501698314279857,1031851896068059419,17321371129106788386,1302128192109483549,2157331831956037377,1239374071110688566,10436280628489084678,3127219970986172895,4062774472537403713,11969990643533880816,2157705936257539910,16509626957602615750,7052590775530468272,1975748547948163505,2464513660905709346,16138119245289611122,17809236174294708337,3705572938789893917,8583287433772495327,4211392966704001503,1329244110233235935,8301995001879852956,2159331374867969979,8205408109140762583,2291120736162668383,17709773873248416545,512846728420599837,17546551172724494011,16104241515053664285,8174560529959298689,13220349636590923207,9358329789657767801,12953410747586059768,14365484189474866114,14098551609130076597,30517]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_7 : List (List Nat) := [[w29,w12,w4,w2,w17],[w49,w12,w4,w2,w17],[w12,w4,w47,w2,w17],[w50,w12,w4,w2,w17],[w3,w4,w148,w2,w17],[w150,w3,w4,w2,w17],[w189,w3,w23,w4,w2,w17],[w189,w3,w4,w2,w19,w17],[w20,w189,w3,w4,w2,w17],[w16,w189,w3,w4,w2,w17],[w189,w3,w28,w4,w2,w17],[w49,w189,w3,w4,w2,w17],[w189,w3,w4,w47,w2,w17],[w88,w189,w3,w4,w2,w17],[w3,w4,w192,w2,w17],[w3,w4,w196,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_7 : LevelN true s16_T 5 s16_d_5_7 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 301 [16655006004629614450,9043755577325860145,2158850911956334396,16085833303339457768,656948662636507521,16112603110327816671,13420461474663232369,6662092547711433145,12856553308293215687,16102258442174378278,17690666352452268945,3688665585549281309,14164347984057349573,13892322679008746613,9358287069422292048,2441298535299532233,16073663401961787964,2159354935074747793,191717389620076425,13339081631990944032,16216376155707183583,15644938383997845698,729003667444634079,1881934078389646593,2389755474020241887,1301621784760787423,11664280282567447007,17442908777939590933,1299167405039180317,617519892364647659,1950877903480758587,5533790474182201889,11174012496239270321,5233709957562571185,2452950927072173556,12817568560722286256,12258218442929236758,2480095648301228511,1091]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_8 : List (List Nat) := [[w198,w3,w23,w4,w2,w17],[w198,w3,w4,w2,w19,w17],[w198,w20,w3,w4,w2,w17],[w198,w16,w3,w4,w2,w17],[w8,w4,w2,w17],[w16,w3,w4,w2,w17],[w3,w4,w2,w122],[w63,w3,w4,w2,w17],[w63,w3,w4,w2],[w49,w3,w23,w2,w17],[w3,w23,w4,w47,w2,w17],[w50,w3,w23,w4,w2,w17],[w9,w4,w2,w17],[w3,w4,w2,w19,w17,w38],[w49,w3,w4,w2,w19,w17],[w3,w4,w47,w19,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_8 : LevelN true s16_T 5 s16_d_5_8 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 264 [1299184996701576688,17379894666995572212,2157296453718969117,12816984719192359211,16091513329958379284,144678391934754209,6565675274213966561,1295972029869502943,11476434089940233138,11486978269777711109,13669042656828973143,625794311943850749,13970185980725205358,16083231618961634103,16114406395232517489,16941962070761356803,873121994096369419,13969896711470838240,4414405027668377090,13969952800887487755,17704176817132286723,10666387656157385501,2159108644502440704,15789050170873778275,2157304069415551455,4648242010299351132,1305511526894842335,7790653767671484945,6004296788515495414,13970125621684989967,17524695406322245433,13969979097925602333,1125268645625854391,368041854854984702,5995958092417038832,37972]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_9 : List (List Nat) := [[w3,w4,w2,w37,w17],[w3,w4,w2,w37],[w101,w3,w4,w2],[w228,w4,w2,w17],[w3,w4,w2,w35,w17],[w20,w16,w3,w17],[w39,w16,w3,w4,w2,w17],[w39,w16,w4,w2,w17],[w71,w16,w4,w2,w17],[w16,w77,w3,w4,w2,w17],[w90,w16,w3,w4,w2,w17],[w90,w3,w4,w2,w17],[w16,w3,w4,w2,w17,w73],[w82,w16,w3,w4,w2,w17],[w16,w3,w4,w70,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_9 : LevelN true s16_T 5 s16_d_5_9 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 283 [11664077986966535231,11092459671869322451,13673455868163631040,8283485528112038918,16092719594609309775,3700354762570784705,3831751818029693525,6001808003658216501,9193245620737587539,3723160017068958971,2166813139996254213,149205171054007776,3762392314394047744,2159722643143647283,2097952976870170429,18001414982762746335,16126578808078707997,11237076159985472929,13525947812050353199,2159915314837577515,15122918443063398381,3323078052481474047,16086327864934217270,14679168384933688545,13476773392625416991,17861803301613533471,9776784800141512221,16275936614261317511,14677564208235552252,17428928487557504511,2242220738997984752,17578076686509076959,11094039197481258781,6481508756134228447,13448172758910578573,2159724369454952624,2160522695716500511,5809394982585491373,16275937713825374076,15123033801298419185,3323092414865808891,14924351860822958559,16126578770465382331,69490507778]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_10 : List (List Nat) := [[w3,w4,w70,w2,w17],[w16,w3,w28,w2,w17],[w16,w3,w4,w2,w17,w38],[w16,w49,w3,w4,w2,w17],[w16,w49,w3,w2,w17],[w16,w3,w4,w47,w2,w17],[w16,w3,w4,w47,w17],[w50,w16,w3,w4,w2,w17],[w88,w16,w3,w4,w17],[w209,w4,w2,w17],[w140,w3,w4,w2,w17],[w49,w3,w4,w2,w17],[w3,w28,w4,w47,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_10 : LevelN true s16_T 5 s16_d_5_10 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 282 [17375453469716512527,2890739428922306605,3481333038000844880,16095915610372955907,2161217558590387970,17428649117355076542,2161322102654885699,17943149511520038968,16122937222094626861,8953206586215693570,2161168029762716995,16112119351357195711,972638916385395970,16275785136791019264,17294874672334566324,84987863116320541,2161603576612123475,3543753123502939976,10394444739040776927,17690666771682820831,2158790123457674781,6132739537777924958,206959558075105424,16070271594466877937,12322657409498220050,17428785423551959775,8083385239180123914,3843561557409672693,18209990493259236096,5700980145546977236,3311939939929628148,1360069692814974928,17501271834555919859,5265516509201006893,16078161912564624884,6481867078110424082,16068975540671995648,8936287497331014930,11813170774918340403,7713270882510696603,8936557623205499615,206900681621188085,39578]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_11 : List (List Nat) := [[w3,w28,w4,w47,w2],[w50,w3,w28,w4,w2],[w88,w3,w28,w4,w2,w17],[w88,w3,w4,w2,w38],[w3,w4,w93,w2,w17],[w229,w4,w2,w17],[w3,w4,w230,w17],[w3,w4,w123,w2,w17],[w3,w4,w123,w17],[w29,w3,w4,w47,w2],[w231,w49,w3,w4,w2,w17],[w49,w232,w3,w4,w2,w17],[w90,w49,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_11 : LevelN true s16_T 5 s16_d_5_11 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 254 [2161656928317796842,12142231700050071300,157057140998231466,12365480361095721706,12225947750686915257,17338832154501521067,14700558060083255325,2512730801911770621,1871632266014542339,13672087200766963187,18218224736439386125,16073025093528797162,17302633732553883138,4746685090352931322,693284420555513336,11140426763719532412,12992238253213576004,1523025012936679437,3842661834571571230,6160372476590462291,2387297226939446595,14966620390353740511,9358451414245828090,4930034865104494076,3312435868144845971,3314191525952249746,16903216213790050738,11768930720939126258,2161237298190454698,2157862070031343542,12929801742352310153,3311055299713055513,17428652578866126834,114598]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_12 : List (List Nat) := [[w49,w3,w4,w2,w111,w17],[w121,w49,w3,w4,w2,w17],[w49,w3,w55,w4,w2,w17],[w3,w55,w4,w2,w17],[w49,w3,w4,w47,w2,w17],[w49,w3,w4,w2,w102],[w88,w49,w3,w4,w2,w17],[w88,w49,w3,w4,w2],[w233,w3,w4,w47,w2,w17],[w234,w3,w4,w47,w2,w17],[w3,w137,w4,w47,w2,w17],[w3,w4,w47,w2,w40,w17],[w3,w4,w2,w40,w17],[w98,w3,w4,w47,w2,w17],[w90,w3,w4,w47,w2,w17],[w235,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_12 : LevelN true s16_T 5 s16_d_5_12 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 257 [9358381037940388575,13330675648605400575,3310764612038426800,1798118085622882099,2952870636284747251,17371191906834354655,14919283306597012269,185174358668526283,17595757792623194185,1089304594493746205,3310340022701370283,6892252214441573491,1359822254935186939,829557268146307250,17868963572291281631,1011902588584506255,3665810447375253507,16126531269791970051,1011902544379351826,12735538778354004144,6267919403314261488,813445862783709327,16087189855964159774,16134460068256938546,13164333156516935920,17854047794251036337,17353264356822864173,17428881277323435888,5033617158292188661,17421260244382588069,5484806080658792412,3313065058200707551,15842260554970168049,3312031431597871583,5899630824652382179,16071765070407982856,2159847516134045234,301161804333244255,10751026762827768289,22351010116]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_d_5_13 : List (List Nat) := [[w3,w236,w2,w17],[w103,w3,w4,w2,w17],[w103,w3,w2,w17],[w3,w4,w105,w2,w17],[w3,w4,w47,w2,w17],[w212,w4,w2,w17],[w3,w4,w99,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_5_13 : LevelN true s16_T 5 s16_d_5_13 := levelStep_fast (nl := 530) (nx := s16_x_4) (decHints s16_P 197 [11476462376328713184,1243801866963615243,229739733973131041,17581805842834850880,3843051479470177359,3311063678095477075,3311626627669307204,6139344812409828708,5763854647836210249,16078169278821374705,17708680694174972497,13837484998303395613,13333763836282604215,12807497719796077270,4947901235874864902,2168275271435961139,2512818604698898706,3401683999795622578,3310471468770495472,16082967736217837972,34903283394085682]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_d_5 : List (List Nat) := (((s16_d_5_0 ++ (s16_d_5_1 ++ s16_d_5_2)) ++ ((s16_d_5_3 ++ s16_d_5_4) ++ (s16_d_5_5 ++ s16_d_5_6))) ++ ((s16_d_5_7 ++ (s16_d_5_8 ++ s16_d_5_9)) ++ ((s16_d_5_10 ++ s16_d_5_11) ++ (s16_d_5_12 ++ s16_d_5_13))))
set_option maxRecDepth 16384 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := (LevelN_append (LevelN_append (LevelN_append s16_l_5_0 (LevelN_append s16_l_5_1 s16_l_5_2)) (LevelN_append (LevelN_append s16_l_5_3 s16_l_5_4) (LevelN_append s16_l_5_5 s16_l_5_6))) (LevelN_append (LevelN_append s16_l_5_7 (LevelN_append s16_l_5_8 s16_l_5_9)) (LevelN_append (LevelN_append s16_l_5_10 s16_l_5_11) (LevelN_append s16_l_5_12 s16_l_5_13))))
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 181 = s16_d_5.length := by decide +kernel
def s16_d_6_0 : List (List Nat) := [[w0,w3,w4,w2,w17],[w4,w1,w2,w17],[w13,w3,w4,w2,w17],[w13,w4,w2,w17],[w14,w3,w4,w2,w17],[w14,w4,w2,w17],[w11,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 181) (nx := s16_x_5) (decHints s16_P 264 [14988067521392198146,2450488355168256000,7058600687772754450,6703906023397050383,9033700588636893680,1233458721554889487,15064981733750411601,2387507182932205615,1080880459329708322,9437064063005690833,17402470875330153980,3390435475903295377,17446664714144763146,1315599881191825329,1234584505728045074,16290120266647933329,6133658678778323475,17730633597742690549,4548388625164681072,17375486939577255167,6900347317254746370,2806146118504629503,133403824029525237,1806244862808388849,6260586365447335697,6714766960120624435,87374671]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_1 : List (List Nat) := [[w12,w4,w2,w17],[w189,w3,w4,w2,w17],[w198,w3,w4,w2,w17],[w3,w23,w4,w2,w17],[w3,w4,w2,w19,w17],[w20,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 181) (nx := s16_x_5) (decHints s16_P 255 [11465651863029116706,17415150362854815070,1158008194083991338,8003201175842266927,4549222634308587046,17984966597315335152,1158008493829549882,8003201175842266831,17501571864091250218,11044116285175328563,337489605211195716,17997963237120753154,17501159899009138665,18189790473228509412,17719128438964813914,734035032410949108,3616495303710749525,10139565119943026881,7705762657257653504,6139869051935004144,16110876969463151349,17365915494045269920,17293980900167518989,17701947220722457357,17671573667004981027,14282776822]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_2 : List (List Nat) := [[w16,w3,w4,w2,w17],[w3,w28,w4,w2,w17],[w3,w4,w2,w17,w38],[w29,w3,w4,w2,w17],[w49,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_2 : LevelN true s16_T 6 s16_d_6_2 := levelStep_fast (nl := 181) (nx := s16_x_5) (decHints s16_P 266 [18136765292885831807,12610084819594846759,12653619177683117049,17351525995281135099,15348161682148699952,8020916777698803643,17762012144849944335,1512226566995831,1093813989642666498,5754744852445142785,16202999039271435720,3317603716037607507,10605897896963343487,18147007566297679865,4365381963298697233,4329124832613798063,11024970236251516674,6888325537443981305,9044917751465286,6853923788931783409,17676590320961251320,3406007399591071522,16931727316933508610,13806226639679072689,15050837056408216560,1126174504802851832,8025679183036269566,11185519460575541680,9176066743027567033,10488771792398290950,11924111]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6_3 : List (List Nat) := [[w3,w4,w47,w2,w17],[w3,w4,w2,w17,w102],[w50,w3,w4,w2,w17],[w88,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6_3 : LevelN true s16_T 6 s16_d_6_3 := levelStep_fast (nl := 181) (nx := s16_x_5) (decHints s16_P 235 [17779120007596651823,8138685204872474936,13497101932620611135,270052797749125878,10305327622010298591,17834063618970182644,11959695397049040775,11340615101866465689,15219169274506705679,3618008231782402393,17962969210466675153,7562954805748237592,10688507793613614069,14265437800699576645,14415834698881763732,5742917195696726768,5696003019067117766,4749402907718907231,1536345558658291029,3482752281176957151,17932224639341949413,14209761679238319169,17669087316088024916,13110699349294022485,156586837]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_d_6 : List (List Nat) := ((s16_d_6_0 ++ s16_d_6_1) ++ (s16_d_6_2 ++ s16_d_6_3))
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append (LevelN_append s16_l_6_0 s16_l_6_1) (LevelN_append s16_l_6_2 s16_l_6_3))
def s16_x_6 := toC16 s16_d_6
theorem s16_n_6 : 22 = s16_d_6.length := rfl
def s16_d_7 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 22) (nx := s16_x_6) (decHints s16_P 28 [7058599869125022316,2244431509505343730,1108724502233981175,76280805583598588]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 1248933334136199744
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s17_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (281470681808895,8,[1,0,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(14757395258967641292,6,[0,3,2,4],false),(281470681808895,8,[1,0,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[6,9,12,18,20,24],[1,2,4,7,8,13,25,26])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [64,512,4096,262144,1048576,16777216]
def s17_QM : List Nat := [2,4,16,128,256,8192,33554432,67108864]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 3 3 255 6 8 256 1103823438081 281474976710655 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,0,1]]
def s17_d_8 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_8 : LevelN true s17_T 8 s17_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 21 [2387225706020020257,199237921]) s17_cfg (LevelN_nil true s17_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T : Nat := 8233831657040540228
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,5,[0,3,1],false) := mkSlice (w := 0) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(1085102592571150095,5,[0,3,1],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[2,9,12,13,14],[0,3,5,8,10,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,512,4096,8192,16384]
def s18_QM : List Nat := [1,8,32,256,1024,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 63 5 6 64 17043521 1073741823 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [45024]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T : Nat := 1423159197935080384
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[],[6,9,12],[1,2,4,11,13,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,512,4096]
def s19_QM : List Nat := [2,4,16,2048,8192,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 63 3 6 64 4161 262143 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [53216]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 17708423943926379968
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide)) (by decide +kernel)
def s20_PM : List Nat := [64,128,1024,8192,16384]
def s20_QM : List Nat := [4,16,2048]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 7 5 3 8 4681 32767 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := []
def s20_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 4030730188650186688
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,6,[1,2,4,3],false) := mkSlice (w := 0) s21_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (12297829382473034410,6,[1,3,4,2],false) := mkSlice (w := 1) s21_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (2459565876494606882,3,[2,4,3],false) := mkSlice (w := 1) s21_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14757170082422194176,4,[0,3,2],false) := mkSlice (w := 18) s21_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (281470681808895,6,[0,2,1,3],false) := mkSlice (w := 0) s21_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (11574427654092267680,3,[3,1,4],false) := mkSlice (w := 5) s21_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (18374966859414961920,4,[4,0,1,2],true) := mkSlice (w := 8) s21_B s20_B s20_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,6,[1,2,4,3],false),(12297829382473034410,6,[1,3,4,2],false),(2459565876494606882,3,[2,4,3],false),(14757170082422194176,4,[0,3,2],false),(281470681808895,6,[0,2,1,3],false),(11574427654092267680,3,[3,1,4],false),(18374966859414961920,4,[4,0,1,2],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_6
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(1,0,2),(0,0,3)]),(1,[(1,0,2),(0,0,1)]),(1,[(1,0,2)]),(0,[(1,0,2)]),(1,[(1,0,2),(0,4,3)]),(0,[(1,0,2),(0,4,1)]),(1,[(3,2,3)]),(0,[(2,1,2)]),(5,[]),(6,[]),(1,[(3,2,3),(3,1,3)]),(0,[(0,0,1)]),(4,[(0,1,2)]),(0,[(2,0,1)]),(0,[(0,0,3)]),(4,[(0,2,3)]),(0,[(2,0,3)]),(4,[(2,2,3)]),(0,[(0,1,3)]),(1,[(0,1,3)]),(4,[(0,1,3)]),(0,[(1,1,3)]),(4,[(1,1,3)]),(0,[(2,1,3)]),(1,[(3,1,3)]),(4,[(2,1,3)]),(0,[(3,1,3)]),(4,[(3,1,3)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[6,7,9,10,20,23,24,25,26,28,29],[1,2,4,5,11,12,13,14,16,19,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [64,128,512,1024,1048576,8388608,16777216,33554432,67108864,268435456,536870912]
def s21_QM : List Nat := [2,4,16,32,2048,4096,8192,16384,65536,524288,134217728,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 33 33 8191 11 13 8192 (ofL [4504149450301441,144132782409646112,1024]) (ofL [1152921504606846975,1152921504606846975,8388607]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[3,2,13,1,0,4,14,7,11,33,8,23,34,35,36,37],[40,38,12,24,5,6,39,9,10,16,41,42,19,43,44,25],[46,28,29,30,48,31,15,17,18,20,21,22,45,26,47,27],[32]]
def s21_d_3 : List (List Nat) := [[w88,w3,w28,w237]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 1 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w88,w140,w3,w4,w18],[w3,w28,w2,w102,w30],[w88,w3,w28,w2,w30],[w3,w28,w237,w2,w17],[w3,w4,w47,w237,w17],[w3,w4,w2,w17,w238],[w3,w4,w2,w239,w17],[w88,w3,w4,w237,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 1) (nx := s21_x_3) (decHints s21_P 3 [2457]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 8 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w63,w3,w4,w2,w17,w18],[w3,w4,w2,w35,w17,w18],[w140,w3,w4,w2,w17,w18],[w3,w28,w2,w17,w30],[w3,w28,w4,w2,w102,w18],[w88,w3,w28,w4,w2,w18],[w3,w4,w123,w2,w17,w18],[w29,w88,w3,w4,w2,w18],[w3,w4,w47,w2,w17,w30],[w3,w4,w2,w17,w102,w30],[w50,w3,w4,w2,w17,w30],[w88,w3,w4,w2,w17,w30],[w3,w4,w237,w2,w17],[w240,w3,w4,w47,w2,w17],[w3,w236,w2,w17,w18],[w240,w50,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 8) (nx := s21_x_4) (decHints s21_P 87 [12365636652607030068,12803753397263768491,361469640275133362,752218790271011751,15837752906154182561,1040003981106123,2382793503407627083,12352386]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 16 = s21_d_5.length := rfl
def s21_d_6_0 : List (List Nat) := [[w3,w23,w4,w2,w17,w18],[w20,w3,w4,w2,w17,w18],[w3,w28,w4,w2,w17,w18],[w29,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w30],[w3,w4,w47,w2,w17,w18],[w3,w4,w2,w17,w102,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 16) (nx := s21_x_5) (decHints s21_P 240 [12754452535114477876,1360246933263818430,4904644294595379280,16148525146843656979,2513028229216882706,2025511537804001600,94598545202614289,17035792479820972288,13479854313852580160,16145809013824558304,12067991638816676706,13893522250626105831,12918769826307834818,1779116160139179064,2666221304256901136,2604806967491084902,73133012160754740,6134575466395012098,327712]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w50,w3,w4,w2,w17,w18],[w88,w3,w4,w2,w17,w18],[w240,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 16) (nx := s21_x_5) (decHints s21_P 93 [2357089052603396964,14296333727981437010,2541202032038144194,10426815348741171,6587405893253223712,16166761725656456508,6773950931810328199,2736732]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6 : List (List Nat) := (s21_d_6_0 ++ s21_d_6_1)
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append s21_l_6_0 s21_l_6_1)
def s21_x_6 := toC16 s21_d_6
theorem s21_n_6 : 10 = s21_d_6.length := rfl
def s21_d_7 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 10) (nx := s21_x_6) (decHints s21_P 38 [1948191892105978691,7732685714159764144,23938568602475451,5]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 6877101567236923248
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s22_B s5_B s5_L (by decide +kernel)
def s22_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,5,6,8,9,10,12],[0,2,7,13])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,256,512,1024,4096]
def s22_QM : List Nat := [1,4,128,8192]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 7 4 16 17895697 268435455 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 8536140394893047414
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := []
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := fun _ h => by cases h
def s23_C : List (Nat × List (Nat × Nat × Nat)) := []
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[0],[]],[1,2,4,5,6],[0,3,7])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide +kernel)
def s23_PM : List Nat := [2,4,16,32,64]
def s23_QM : List Nat := [1,8,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 0 0 7 5 3 8 4681 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,2,1,3]]
def s23_d_1 : List (List Nat) := [[w3,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_1 : LevelN true s23_T 1 s23_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 0) rfl rfl (by decide +kernel)
def s23_x_1 := toC16 s23_d_1
theorem s23_n_1 : 1 = s23_d_1.length := rfl
def s23_d_2 : List (List Nat) := [[w3,w4,w15],[w16,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 1) (nx := s23_x_1) (decHints s23_P 1 [0]) s23_cfg s23_l_1 s23_n_1 rfl (by decide +kernel)
def s23_x_2 := toC16 s23_d_2
theorem s23_n_2 : 2 = s23_d_2.length := rfl
def s23_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 2) (nx := s23_x_2) (decHints s23_P 4 [12321]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 8608199088459380598
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 15 8 4 16 286331153 4294967295 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [2784]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 3968857731583194900
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s25_B s7_B s7_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(1085102592571150095,3,[0,1,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(1,0,2)]),(2,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,4,8,9,10,12,13],[0,3,5,6,11,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,16,256,512,1024,4096,8192]
def s25_QM : List Nat := [1,8,32,64,2048,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 4 4 127 7 7 128 4432676798593 562949953421311 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,3,4,5,2,6]]
def s25_d_3 : List (List Nat) := [[w241,w4,w2,w17],[w3,w4,w2,w242]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 2 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w3,w4,w2,w19,w17],[w20,w3,w4,w2,w17],[w3,w4,w2,w38]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 2) (nx := s25_x_3) (decHints s25_P 8 [290788400]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := rfl
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decHints s25_P 16 [2387208386098965472,1]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 3978671972375008532
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(71777214294589695,6,[0,1,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[2,4,8,16,21,25,26],[0,3,5,9,23,27,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,16,256,65536,2097152,33554432,67108864]
def s26_QM : List Nat := [1,8,32,512,8388608,134217728,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 127 7 7 128 4432676798593 562949953421311 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [143328]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 239820339525452628
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[3,1,2],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[3,1,2],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[2,4,8,9],[0,1,3,5,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,16,256,512]
def s27_QM : List Nat := [1,2,8,32,1024,2048,4096,8192]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 4 8 256 16843009 4294967295 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1248]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 6292750599097440084
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s28_B s7_B s7_L (by decide +kernel)
def s28_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[2,4,8,9],[0,1,3,5])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [4,16,256,512]
def s28_QM : List Nat := [1,2,8,32]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 15 4 4 16 4369 65535 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 18326552424675081812
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
def s29_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[2,4,9],[0,1,3,8])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,16,512]
def s29_QM : List Nat := [1,2,8,256]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 15 3 4 16 273 4095 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 18445148961510151488
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (868082074056920076,3,[0,4,3],false) := mkSlice (w := 2) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (57421771435671756,3,[0,4,2],false) := mkSlice (w := 2) s30_B s10_B s10_L (by decide +kernel)
def s30_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false),(3689348814741910323,4,[0,2,3,4],false),(868082074056920076,3,[0,4,3],false),(57421771435671756,3,[0,4,2],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[6,10,12,17,20,23,24,29],[1,2,4,7,13,16])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [64,1024,4096,131072,1048576,8388608,16777216,536870912]
def s30_QM : List Nat := [2,4,16,128,8192,65536]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 63 8 6 64 4467856773185 281474976710655 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,1,2,3,4,5]]
def s30_d_4 : List (List Nat) := [[w3,w4,w15,w17,w18],[w3,w4,w2,w26,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 2 = s30_d_4.length := rfl
def s30_d_5 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 2) (nx := s30_x_4) (decHints s30_P 14 [9869285110653968]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 8609887964089841532
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,3,4,5,6,8,9,10],[0,7,11])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,32,64,256,512,1024]
def s31_QM : List Nat := [1,128,2048]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 7 8 3 8 2396745 16777215 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1248]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 8608478957118387712
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s32_B s24_B s24_L (by decide +kernel)
def s32_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[9,10,12,17,18,20,21,22,24],[1,2,4,8,19,23])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [512,1024,4096,131072,262144,1048576,2097152,4194304,16777216]
def s32_QM : List Nat := [2,4,16,256,524288,8388608]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 9 6 64 285942833483841 18014398509481983 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [2016]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 8602006544481023840
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s33_B s23_B s23_L (by decide +kernel)
def s33_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[5,6,9,10,12],[1,2,4,11])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [32,64,512,1024,4096]
def s33_QM : List Nat := [2,4,16,2048]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 15 5 4 16 69905 1048575 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0]]
def s33_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 8502925840827315712
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,8,12),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s34_B s23_B s23_L (by decide +kernel)
def s34_Z : List SliceD := [(18374966859414961920,4,[0,1,2],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[],[9,10,12,13,14],[1,2,4,8,11,15])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [512,1024,4096,8192,16384]
def s34_QM : List Nat := [2,4,16,256,2048,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 5 6 64 17043521 1073741823 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[0]]
def s34_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2016]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 4571167229301754976
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s35_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (281470681808895,8,[0,3,2,1],false) := mkSlice (w := 0) s35_B s16_B s16_L (by decide +kernel)
def s35_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,2,4,3],false),(281470681808895,8,[0,3,2,1],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[5,6,10,20,22,24,29],[1,4,7,8,13,14,16,23,31])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [32,64,1024,1048576,4194304,16777216,536870912]
def s35_QM : List Nat := [2,16,128,256,8192,16384,65536,8388608,2147483648]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[2,0,1]]
def s35_d_8 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 22 [2310382901616779553,2413830433]) s35_cfg (LevelN_nil true s35_T 7) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 9 := lowSearch s35_B s35_l_8 (by decide +kernel)

def s36_T : Nat := 6157552226953069856
def s36_R : List Nat := [0,1,2,3,4]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (56294136361779,5,[0,2,3],false) := mkSlice (w := 0) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (71776119077928960,3,[0,1,2],false) := mkSlice (w := 16) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (67555025218437360,3,[1,0,4],false) := mkSlice (w := 4) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s36_B s18_B s18_L (by decide +kernel)
def s36_Z : List SliceD := [(56294136361779,5,[0,2,3],false),(71776119077928960,3,[0,1,2],false),(67555025218437360,3,[1,0,4],false),(6148914691236517205,4,[2,1,3,4],false),(3689348814741910323,6,[0,3,4,2],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,2),(2,3,0)]),(1,[]),(2,[]),(3,[]),(4,[]),(0,[(3,0,1)]),(0,[(3,0,1),(1,3,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(4,[(0,0,1)]),(4,[(1,0,2),(0,4,3)]),(4,[(2,0,1)]),(0,[(1,1,2)]),(4,[(0,1,3)]),(0,[(3,1,2)]),(0,[(0,1,2),(1,3,0)]),(0,[(0,1,2)]),(4,[(0,0,3)]),(4,[(3,0,3)]),(0,[(1,0,1)]),(4,[(2,0,3)]),(4,[(3,1,3)]),(0,[(2,1,2)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,8,10,18,20,21,22,24,28,30],[1,2,4,7,11,12,13,14,16,17,19,23,25,27,29,31])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,256,1024,262144,1048576,2097152,4194304,16777216,268435456,1073741824]
def s36_QM : List Nat := [2,4,16,128,2048,4096,8192,16384,65536,131072,524288,8388608,33554432,134217728,536870912,2147483648]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 25 25 65535 10 16 65536 (ofL [281479271743489,4503668347895824,16777472]) (ofL [1152921504606846975,1152921504606846975,1099511627775]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[2,4,0,3,5,9,7,16,20,27,28,38,25,26,29,37],[10,14,32,33,41,42,44,46,49,50,51,52,6,30,31,34],[35,8,36,39,40,43,45,13,48,15,53,21,1,11,47,18],[54,19,57,58,59,61,62,64,65,72,73,12,17,22,55,56],[60,63,66,67,68,69,70,71,74,75,76,77,78,23,24,79],[80,81]]
def s36_d_3 : List (List Nat) := [[w3,w243,w102,w18],[w159,w3,w38,w18],[w244,w3,w2,w38],[w82,w3,w38,w245]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_3 : LevelN true s36_T 3 s36_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide +kernel)
def s36_x_3 := toC16 s36_d_3
theorem s36_n_3 : 4 = s36_d_3.length := rfl
def s36_d_4_0 : List (List Nat) := [[w3,w2,w125,w38,w18],[w3,w65,w2,w246,w18],[w3,w247,w65,w2,w18],[w3,w65,w2,w17,w248],[w3,w2,w17,w141,w18],[w67,w3,w2,w17,w18],[w249,w3,w65,w2,w17],[w3,w2,w246,w38,w18],[w3,w4,w2,w246,w248],[w3,w2,w246,w141,w18],[w3,w250,w2,w17,w18],[w3,w243,w2,w17,w18],[w12,w3,w38,w102,w18],[w3,w2,w26,w38,w248],[w251,w2,w26,w38,w18],[w252,w2,w26,w38,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4_0 : LevelN true s36_T 4 s36_d_4_0 := levelStep_fast (nl := 4) (nx := s36_x_3) (decHints s36_P 3 [111026]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_d_4_1 : List (List Nat) := [[w3,w2,w40,w26,w18],[w253,w3,w4,w2,w18],[w3,w2,w195,w17,w18],[w251,w2,w17,w38,w248],[w252,w2,w17,w38,w248],[w3,w2,w38,w102,w248],[w254,w3,w17,w38,w18],[w255,w3,w2,w38,w18],[w3,w93,w38,w102,w18],[w3,w256,w2,w38,w18],[w3,w2,w38,w245],[w82,w88,w3,w38,w18],[w3,w257,w2,w17,w18],[w244,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4_1 : LevelN true s36_T 4 s36_d_4_1 := levelStep_fast (nl := 4) (nx := s36_x_3) (decHints s36_P 10 [2712195494325021]) s36_cfg s36_l_3 s36_n_3 rfl (by decide +kernel)
def s36_d_4 : List (List Nat) := (s36_d_4_0 ++ s36_d_4_1)
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := (LevelN_append s36_l_4_0 s36_l_4_1)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 30 = s36_d_4.length := rfl
def s36_d_5_0 : List (List Nat) := [[w3,w4,w2,w17,w125,w18],[w3,w4,w2,w17,w258],[w14,w3,w2,w17,w38,w18],[w3,w4,w2,w15,w17,w248],[w3,w139,w2,w17,w18],[w3,w4,w2,w259,w18],[w3,w4,w2,w180,w18],[w3,w4,w2,w17,w260],[w12,w3,w65,w2,w17,w18],[w3,w65,w2,w17,w18],[w12,w3,w4,w2,w246,w18],[w3,w4,w2,w17,w246,w18],[w3,w4,w2,w246,w18],[w261,w3,w4,w2,w17,w18],[w12,w3,w247,w4,w2,w18],[w3,w247,w4,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5_0 : LevelN true s36_T 5 s36_d_5_0 := levelStep_fast (nl := 30) (nx := s36_x_4) (decHints s36_P 57 [3594189169269678619,12970404310510935571,7112241278799170194,5027790046589839280,30456336462825830]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_d_5_1 : List (List Nat) := [[w12,w3,w4,w2,w17,w248],[w12,w3,w2,w17,w38,w18],[w12,w3,w4,w17,w102,w18],[w50,w12,w3,w4,w17,w18],[w3,w148,w2,w17,w18],[w3,w4,w262,w17,w18],[w150,w3,w4,w17,w18],[w3,w4,w2,w17,w263],[w3,w4,w2,w17,w26,w248],[w3,w2,w17,w26,w38,w18],[w3,w2,w26,w38,w18],[w3,w4,w47,w2,w26,w18],[w50,w3,w4,w2,w26,w18],[w3,w4,w135,w2,w17,w18],[w3,w4,w196,w2,w17,w18],[w3,w4,w2,w17,w264]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5_1 : LevelN true s36_T 5 s36_d_5_1 := levelStep_fast (nl := 30) (nx := s36_x_4) (decHints s36_P 55 [12703383766902541098,16213803156533161492,11280391169609179137,12401428689554978059,31466084]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_d_5_2 : List (List Nat) := [[w198,w3,w2,w17,w38,w18],[w198,w3,w4,w2,w102,w18],[w198,w88,w3,w4,w2,w18],[w3,w265,w2,w17,w18],[w27,w3,w2,w38,w18],[w3,w2,w17,w38,w248],[w266,w3,w2,w17,w248],[w3,w4,w2,w17,w102,w248],[w50,w3,w4,w2,w17,w248],[w3,w4,w267,w2,w17,w248],[w268,w3,w4,w2,w17,w248],[w251,w3,w2,w17,w38,w18],[w3,w2,w17,w38,w269,w18],[w270,w3,w2,w17,w38,w18],[w252,w3,w2,w17,w38,w18],[w3,w2,w38,w102,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5_2 : LevelN true s36_T 5 s36_d_5_2 := levelStep_fast (nl := 30) (nx := s36_x_4) (decHints s36_P 65 [14922871128941061,2503081104633757741,71127279392137419,2331962701460292563,7767544101242444864,1142817755]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_d_5_3 : List (List Nat) := [[w88,w3,w2,w38,w18],[w3,w93,w2,w17,w38,w18],[w82,w3,w2,w17,w38,w18],[w3,w4,w2,w271,w17,w18],[w3,w2,w40,w17,w18],[w255,w3,w4,w2,w17,w18],[w3,w256,w4,w2,w17,w18],[w3,w99,w2,w17,w18],[w3,w4,w2,w17,w245]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5_3 : LevelN true s36_T 5 s36_d_5_3 := levelStep_fast (nl := 30) (nx := s36_x_4) (decHints s36_P 51 [8070726513626120427,11173695411882836163,15860944497304358144,536875053540618752,123131]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_d_5 : List (List Nat) := ((s36_d_5_0 ++ s36_d_5_1) ++ (s36_d_5_2 ++ s36_d_5_3))
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := (LevelN_append (LevelN_append s36_l_5_0 s36_l_5_1) (LevelN_append s36_l_5_2 s36_l_5_3))
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 57 = s36_d_5.length := rfl
def s36_d_6_0 : List (List Nat) := [[w14,w3,w4,w2,w17,w18],[w3,w4,w2,w15,w17,w18],[w11,w3,w4,w2,w17,w18],[w12,w3,w4,w2,w17,w18],[w189,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w26,w18],[w198,w3,w4,w2,w17,w18],[w27,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w248]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6_0 : LevelN true s36_T 6 s36_d_6_0 := levelStep_fast (nl := 57) (nx := s36_x_5) (decHints s36_P 278 [1297347957889618961,1646380206037996208,955678821143773971,1233988510616326451,3536192402151837460,2454878516718604588,9568050523447308561,10091242387545330760,9352202995699296704,13559516119478078136,89281566950376465,8461919352373266,18152697122133180675,3509251871771743317,1374755414681322001,1306347421590426383,4974745706164195345,1238542966148101552,12467570910980808706,2139661834249187328,15911324092687281696,528319364140813]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_d_6_1 : List (List Nat) := [[w3,w2,w17,w38,w18],[w3,w4,w47,w2,w17,w18],[w3,w4,w2,w17,w102,w18],[w50,w3,w4,w2,w17,w18],[w88,w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6_1 : LevelN true s36_T 6 s36_d_6_1 := levelStep_fast (nl := 57) (nx := s36_x_5) (decHints s36_P 166 [18073083825571410745,3157634734645448592,1098051463515287586,2238033800401642046,288776748685852864,3602914899154354948,15068783875556388864,3941832971483788988,1203325317237891120,12907318950114762548,14358741925052363,4613127960298528528,153129117546447620,14039651215175837]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_d_6 : List (List Nat) := (s36_d_6_0 ++ s36_d_6_1)
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := (LevelN_append s36_l_6_0 s36_l_6_1)
def s36_x_6 := toC16 s36_d_6
theorem s36_n_6 : 14 = s36_d_6.length := rfl
def s36_d_7 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := levelStep_fast (nl := 14) (nx := s36_x_6) (decHints s36_P 27 [12953130684363420132,5639848017967755815,6468410244188]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 8 := lowSearch s36_B s36_l_7 (by decide +kernel)

def s37_T : Nat := 6148933438768768610
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s37_s_0 : SliceProp true s37_R s37_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s37_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_1 : SliceProp true s37_R s37_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s37_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_2 : SliceProp true s37_R s37_T (16557098929935,4,[1,3,0],false) := mkSlice (w := 0) s37_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s37_s_3 : SliceProp true s37_R s37_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s37_B s3_B s3_L (by decide +kernel)
def s37_Z : List SliceD := [(4222189076152335,4,[1,0,4],false),(67555025218437360,4,[0,1,4],false),(16557098929935,4,[1,3,0],false),(1080880403494997760,4,[0,1,4],false)]
theorem s37_Z_ok : ∀ s ∈ s37_Z, SliceProp true s37_R s37_T s := by
  intro s hs
  unfold s37_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s37_s_3
  exact absurd hs (by simp)
def s37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1),(1,3,2)]),(1,[]),(0,[]),(2,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(3,[])]
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[1,6,10,16,18,20,24],[0,2,3,4,7,8,11,17,19])
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [2,64,1024,65536,262144,1048576,16777216]
def s37_QM : List Nat := [1,4,8,16,128,256,2048,131072,524288]
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 7 7 511 7 9 512 18049651735527937 9223372036854775807 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
def s37_P : List (List Nat) := [[1,3,6,2,7,8,9,10,11,0,4,5]]
def s37_d_3 : List (List Nat) := [[w3,w4,w102,w272]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 1 [9]) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
def s37_x_3 := toC16 s37_d_3
theorem s37_n_3 : 1 = s37_d_3.length := rfl
def s37_d_4 : List (List Nat) := [[w3,w4,w2,w17,w272],[w0,w3,w4,w102,w18],[w3,w4,w1,w102,w18],[w13,w3,w4,w102,w18],[w22,w3,w4,w102,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_4 : LevelN true s37_T 4 s37_d_4 := levelStep_fast (nl := 1) (nx := s37_x_3) (decHints s37_P 13 [856725777367812]) s37_cfg s37_l_3 s37_n_3 rfl (by decide +kernel)
def s37_x_4 := toC16 s37_d_4
theorem s37_n_4 : 5 = s37_d_4.length := rfl
def s37_d_5 : List (List Nat) := [[w0,w3,w4,w2,w17,w18],[w3,w4,w1,w2,w17,w18],[w13,w3,w4,w2,w17,w18],[w22,w3,w4,w2,w17,w18],[w3,w4,w102,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_5 : LevelN true s37_T 5 s37_d_5 := levelStep_fast (nl := 5) (nx := s37_x_4) (decHints s37_P 41 [153230140092187168,16227279279497543719,314476987286273]) s37_cfg s37_l_4 s37_n_4 rfl (by decide +kernel)
def s37_x_5 := toC16 s37_d_5
theorem s37_n_5 : 5 = s37_d_5.length := rfl
def s37_d_6 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s37_l_6 : LevelN true s37_T 6 s37_d_6 := levelStep_fast (nl := 5) (nx := s37_x_5) (decHints s37_P 36 [16212960858142176852,584909266546983425,33555038]) s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 7 := lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T : Nat := 6151766871644272480
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (2459565876494606882,4,[4,2,3],false) := mkSlice (w := 1) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (264913582878960,4,[0,1,3],false) := mkSlice (w := 4) s38_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s38_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (3472328296227680304,4,[0,4,3],false) := mkSlice (w := 4) s38_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s38_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (67555025218437360,4,[0,1,4],false) := mkSlice (w := 4) s38_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s38_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s38_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s38_B s28_B s28_L (by decide +kernel)
def s38_Z : List SliceD := [(2459565876494606882,4,[4,2,3],false),(264913582878960,4,[0,1,3],false),(12297829382473034410,5,[1,2,3,4],false),(3472328296227680304,4,[0,4,3],false),(1085102592571150095,5,[0,1,3,4],false),(67555025218437360,4,[0,1,4],false),(47851476196393130,4,[1,2,4],false),(1095216660735,4,[0,1,2],false),(14757395258967641292,4,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
theorem s38_Z_ok : ∀ s ∈ s38_Z, SliceProp true s38_R s38_T s := by
  intro s hs
  unfold s38_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s38_s_8
  exact absurd hs (by simp)
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[5,6,9,10,12,13,17,18,19,20,24,26],[1,2,3,4,7,11,15,21,25,27])
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [32,64,512,1024,4096,8192,131072,262144,524288,1048576,16777216,67108864]
def s38_QM : List Nat := [2,4,8,16,128,2048,32768,2097152,33554432,134217728]
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 9 9 1023 12 10 1024 (ofL [1127000493261825,1127000493261825]) (ofL [1152921504606846975,1152921504606846975]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
def s38_P : List (List Nat) := [[3,1,5,0,7,4,6,2,9,8,10,11,12,13,14,15]]
def s38_d_5 : List (List Nat) := [[w273,w3,w2,w17,w18,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 1 [3]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
def s38_x_5 := toC16 s38_d_5
theorem s38_n_5 : 1 = s38_d_5.length := rfl
def s38_d_6 : List (List Nat) := [[w274,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w38,w18],[w3,w4,w2,w17,w18,w30],[w3,w2,w17,w18,w30],[w275,w3,w2,w17,w18],[w3,w4,w17,w102,w18],[w50,w3,w4,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 1) (nx := s38_x_5) (decHints s38_P 186 [8585657835449430129,519940365234567025,4905792330214277632,289406884584108801,4774400811553849646,4049071640266408192,72075190587162937,139050717545763073,135440059016274718,16149455128093925918,2162328232338251803,459400498996642277,1442348287387394530,482]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
def s38_x_6 := toC16 s38_d_6
theorem s38_n_6 : 7 = s38_d_6.length := rfl
def s38_d_7 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 7) (nx := s38_x_6) (decHints s38_P 41 [8678848190797382512,5848770399451521760,82226222516097968]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 2238323168904224528
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s39_B s7_B s7_L (by decide +kernel)
def s39_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s39_Z_ok : ∀ s ∈ s39_Z, SliceProp true s39_R s39_T s := by
  intro s hs
  unfold s39_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s39_s_0
  exact absurd hs (by simp)
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[],[4,8,9,12],[0,5,6,13,14])
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [16,256,512,4096]
def s39_QM : List Nat := [1,32,64,8192,16384]
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 31 4 5 32 33825 1048575 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
def s39_P : List (List Nat) := [[0]]
def s39_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s39_l_3 : LevelN true s39_T 3 s39_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 1 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def s40_T : Nat := 6270787493550247936
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,12,13),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s40_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_1 : SliceProp true s40_R s40_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s40_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_2 : SliceProp true s40_R s40_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s40_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_3 : SliceProp true s40_R s40_T (1085102592571150095,5,[0,1,3,4],false) := mkSlice (w := 0) s40_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_4 : SliceProp true s40_R s40_T (18446462603027742720,6,[2,0,1,3],false) := mkSlice (w := 16) s40_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_5 : SliceProp true s40_R s40_T (3689292520605548544,3,[2,0,3],false) := mkSlice (w := 16) s40_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s40_s_6 : SliceProp true s40_R s40_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s40_B s23_B s23_L (by decide +kernel)
def s40_Z : List SliceD := [(4222189076152335,4,[0,1,4],false),(4919131752989213764,3,[2,3,4],false),(3674993371882992384,3,[0,2,4],false),(1085102592571150095,5,[0,1,3,4],false),(18446462603027742720,6,[2,0,1,3],false),(3689292520605548544,3,[2,0,3],false),(1085086035472220160,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
theorem s40_Z_ok : ∀ s ∈ s40_Z, SliceProp true s40_R s40_T s := by
  intro s hs
  unfold s40_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s40_s_6
  exact absurd hs (by simp)
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,1,2),(1,4,0)]),(4,[]),(4,[(0,1,2),(1,4,3)]),(5,[]),(6,[]),(4,[(1,1,2),(2,4,0)]),(4,[(2,1,2),(1,4,3)]),(6,[(1,0,2)]),(6,[(1,1,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(2,2,3)])]
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[12,14,17,18,24,25,26,30],[1,2,4,6,8,10,13,15,16,19,21,22,27,29,31])
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [4096,16384,131072,262144,16777216,33554432,67108864,1073741824]
def s40_QM : List Nat := [2,4,16,64,256,1024,8192,32768,65536,524288,2097152,4194304,134217728,536870912,2147483648]
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 21 21 32767 8 15 32768 (ofL [35185445863425,35185445863425]) (ofL [1152921504606846975,1152921504606846975]) s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
def s40_P : List (List Nat) := [[0,2,3,1,8,5,11,16,18,22,21,28,25,26,31,24],[27,29,32,43,23,30,14,15,33,34,35,36,37,4,7,12],[13,39,40,42,20,6,9,10,38,41,17,44,45,46,47,48],[19,49]]
def s40_d_3 : List (List Nat) := [[w13,w276,w2,w18],[w276,w228,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_3 : LevelN true s40_T 3 s40_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 0 []) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide +kernel)
def s40_x_3 := toC16 s40_d_3
theorem s40_n_3 : 2 = s40_d_3.length := rfl
def s40_d_4 : List (List Nat) := [[w277,w3,w4,w31,w17],[w278,w3,w4,w2,w17],[w278,w3,w4,w31,w17],[w277,w3,w4,w2,w279],[w277,w3,w4,w5,w17],[w277,w3,w4,w2,w107],[w13,w3,w2,w242,w18],[w277,w3,w4,w15,w26],[w280,w277,w3,w4,w26],[w276,w3,w4,w2,w18],[w228,w3,w2,w242,w18],[w20,w276,w3,w2,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_4 : LevelN true s40_T 4 s40_d_4 := levelStep_fast (nl := 2) (nx := s40_x_3) (decHints s40_P 9 [38806356128]) s40_cfg s40_l_3 s40_n_3 rfl (by decide +kernel)
def s40_x_4 := toC16 s40_d_4
theorem s40_n_4 : 12 = s40_d_4.length := rfl
def s40_d_5_0 : List (List Nat) := [[w3,w4,w2,w31,w17,w18],[w3,w4,w31,w17,w18],[w3,w4,w2,w279,w18],[w281,w3,w4,w2,w17],[w277,w0,w3,w4,w2,w17],[w20,w3,w1,w2,w17,w18],[w282,w3,w4,w2,w17,w18],[w277,w3,w4,w1,w2,w17],[w3,w4,w2,w5,w17,w18],[w3,w4,w2,w107,w18],[w20,w13,w3,w2,w17,w18],[w29,w13,w3,w2,w17,w18],[w277,w13,w3,w4,w2,w17],[w277,w22,w3,w4,w2,w17],[w3,w4,w2,w15,w26,w18],[w3,w15,w19,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_0 : LevelN true s40_T 5 s40_d_5_0 := levelStep_fast (nl := 12) (nx := s40_x_4) (decHints s40_P 83 [2167129805879951891,1493720705014543043,3068096020271567811,3459241958541697099,12833851656315388689,3458817509993164802,1089]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5_1 : List (List Nat) := [[w277,w3,w4,w15,w17],[w3,w4,w2,w259,w18],[w3,w2,w19,w26,w18],[w20,w3,w2,w26,w18],[w280,w3,w4,w2,w26,w18],[w277,w3,w4,w2,w26],[w20,w3,w19,w17,w18],[w3,w283,w4,w2,w17,w18],[w3,w4,w2,w242,w18],[w20,w3,w283,w2,w17,w18],[w20,w228,w3,w2,w17,w18],[w20,w3,w2,w242,w18],[w3,w284,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_5_1 : LevelN true s40_T 5 s40_d_5_1 := levelStep_fast (nl := 12) (nx := s40_x_4) (decHints s40_P 95 [461865299690738148,1159219511505924144,7378779653068031585,72376535813587120,13915571655474872609,88682294408318980,18693762629888]) s40_cfg s40_l_4 s40_n_4 rfl (by decide +kernel)
def s40_d_5 : List (List Nat) := (s40_d_5_0 ++ s40_d_5_1)
theorem s40_l_5 : LevelN true s40_T 5 s40_d_5 := (LevelN_append s40_l_5_0 s40_l_5_1)
def s40_x_5 := toC16 s40_d_5
theorem s40_n_5 : 29 = s40_d_5.length := rfl
def s40_d_6_0 : List (List Nat) := [[w0,w3,w4,w2,w17,w18],[w3,w4,w1,w2,w17,w18],[w13,w3,w4,w2,w17,w18],[w22,w3,w4,w2,w17,w18],[w3,w4,w2,w15,w17,w18],[w11,w3,w4,w2,w17,w18],[w3,w4,w2,w17,w26,w18],[w3,w4,w2,w26,w18],[w198,w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_0 : LevelN true s40_T 6 s40_d_6_0 := levelStep_fast (nl := 29) (nx := s40_x_5) (decHints s40_P 283 [12758735203335278897,3798154432933265689,3544814231345115617,2716554287024845073,3535532086397698320,3459638287069834019,8877636322424114005,149499578620359627,1239353224932429841,70652565048439747,2532222639676637744,3540468484649632802,4995650931068510995,154320992446980658,2441077308746227728,3536828810212270112,14053313526634622995,74087735657266198,1153315648488038636,1223946756029415966,201184]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_1 : List (List Nat) := [[w27,w3,w4,w2,w18],[w3,w4,w2,w19,w17,w18],[w3,w2,w19,w17,w18],[w20,w3,w4,w2,w17,w18],[w20,w3,w2,w17,w18],[w3,w4,w2,w17,w38,w18],[w29,w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_1 : LevelN true s40_T 6 s40_d_6_1 := levelStep_fast (nl := 29) (nx := s40_x_5) (decHints s40_P 201 [4072166665909831424,16374534332725059720,153838311704814370,4995650881155359774,30399427174861858,16437584359527161408,72640485806644739,1241633488600424477,2458474877498892576,21673747995759313,16429139961894288960,221010715180301857,2162292970936598814,9010595786741201,1288055545027432466,639232]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6_2 : List (List Nat) := [[w277,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_6_2 : LevelN true s40_T 6 s40_d_6_2 := levelStep_fast (nl := 29) (nx := s40_x_5) (decHints s40_P 30 [13668620246597314532,2305996941414220334,773972030]) s40_cfg s40_l_5 s40_n_5 rfl (by decide +kernel)
def s40_d_6 : List (List Nat) := (s40_d_6_0 ++ (s40_d_6_1 ++ s40_d_6_2))
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := (LevelN_append s40_l_6_0 (LevelN_append s40_l_6_1 s40_l_6_2))
def s40_x_6 := toC16 s40_d_6
theorem s40_n_6 : 17 = s40_d_6.length := rfl
def s40_d_7 : List (List Nat) := [[w3,w4,w2,w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s40_l_7 : LevelN true s40_T 7 s40_d_7 := levelStep_fast (nl := 17) (nx := s40_x_6) (decHints s40_P 42 [13092002263361887130,15815299533214779056,144746651565359851,5519062672722]) s40_cfg s40_l_6 s40_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 8 := lowSearch s40_B s40_l_7 (by decide +kernel)

def stop_T : Nat := 217021539318411168
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,7,[5,3,4,2,0],false) := mkSlice (w := 2) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,4,3,0],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (6148914691236517205,9,[2,1,4,5,3],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (281470681808895,8,[1,5,2,3,0],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (187647121205930,5,[5,1,3,2],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (1085086035472220160,5,[1,5,0,3],false) := mkSlice (w := 16) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (225176545447116,6,[5,3,0,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (281470681743360,4,[1,3,2],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,5,1,3,0],false) := mkSlice (w := 16) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (71776119077928960,6,[2,5,1,0],false) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18446744069414584320,5,[1,3,4,2],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (9838263505978427528,4,[5,3,4,2],false) := mkSlice (w := 3) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (4919131752989213764,6,[2,5,3,4],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,3,4],false) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (57421771435671756,6,[5,4,0,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294967295,6,[2,1,4,3,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (2459565876494606882,5,[5,2,3,4],false) := mkSlice (w := 1) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,5,0,4,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (47851476196393130,5,[5,1,4,2],false) := mkSlice (w := 1) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (3435973836,4,[2,3,4,0],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (56294136361779,6,[5,2,0,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (71777214277877760,4,[1,4,2],false) := mkSlice (w := 32) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (12297829379609722880,5,[1,3,4,2],false) := mkSlice (w := 33) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (361700864190383365,5,[1,5,4,3],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (67555025218437360,3,[4,5,0],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (264913582878960,3,[3,5,0],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (6148914689804861440,5,[1,3,4,2],false) := mkSlice (w := 32) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (280375465148160,4,[0,1,5,2],true) := mkSlice (w := 8) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4222189076152335,5,[1,5,0,4],false) := mkSlice (w := 0) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (71777214294589695,9,[1,5,4,2,0],false) := mkSlice (w := 0) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (23925738098196565,8,[1,2,4,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (14757395256390660915,8,[1,4,2,3,0],false) := mkEqSlice (src := 1) (dst := 5) stop_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (858993459,4,[2,4,3,0],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (17361641477348724495,7,[2,4,0,1,3],false) := mkEqSlice (src := 2) (dst := 5) stop_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (11936128518282651045,8,[5,1,4,3,0],false) := mkEqSlice (src := 0) (dst := 2) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (12297829381041378645,9,[2,1,4,0,3],false) := mkEqSlice (src := 0) (dst := 5) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (13889313184910721216,4,[3,4,5,0],false) := mkSlice (w := 6) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (17298308644996116495,8,[5,1,2,0,4],false) := mkEqSlice (src := 2) (dst := 3) stop_B s40_B s40_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,7,[5,3,4,2,0],false),(3689348814741910323,8,[2,5,4,3,0],false),(6148914691236517205,9,[2,1,4,5,3],false),(281470681808895,8,[1,5,2,3,0],false),(187647121205930,5,[5,1,3,2],false),(1085086035472220160,5,[1,5,0,3],false),(225176545447116,6,[5,3,0,2],false),(281470681743360,4,[1,3,2],false),(18446462603027742720,7,[2,5,1,3,0],false),(71776119077928960,6,[2,5,1,0],false),(18446744069414584320,5,[1,3,4,2],false),(9838263505978427528,4,[5,3,4,2],false),(4919131752989213764,6,[2,5,3,4],false),(3689348813882916864,4,[2,3,4],false),(57421771435671756,6,[5,4,0,2],false),(4294967295,6,[2,1,4,3,0],false),(2459565876494606882,5,[5,2,3,4],false),(1085102592571150095,6,[1,5,0,4,3],false),(47851476196393130,5,[5,1,4,2],false),(3435973836,4,[2,3,4,0],false),(56294136361779,6,[5,2,0,3],false),(71777214277877760,4,[1,4,2],false),(12297829379609722880,5,[1,3,4,2],false),(361700864190383365,5,[1,5,4,3],false),(67555025218437360,3,[4,5,0],false),(264913582878960,3,[3,5,0],false),(6148914689804861440,5,[1,3,4,2],false),(280375465148160,4,[0,1,5,2],true),(4222189076152335,5,[1,5,0,4],false),(71777214294589695,9,[1,5,4,2,0],false),(23925738098196565,8,[1,2,4,5],false),(14757395256390660915,8,[1,4,2,3,0],false),(858993459,4,[2,4,3,0],false),(17361641477348724495,7,[2,4,0,1,3],false),(11936128518282651045,8,[5,1,4,3,0],false),(12297829381041378645,9,[2,1,4,0,3],false),(13889313184910721216,4,[3,4,5,0],false),(17298308644996116495,8,[5,1,2,0,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,4),(0,5,3)]),(0,[(1,0,4)]),(1,[(0,0,1),(1,1,4)]),(2,[]),(3,[(1,0,2),(1,1,4)]),(4,[(1,1,3)]),(5,[(1,1,2)]),(6,[(1,0,2),(0,4,3)]),(7,[(1,0,2)]),(8,[(1,0,2),(1,1,4)]),(9,[(1,0,2),(1,1,3)]),(2,[(1,0,1)]),(10,[(1,0,3)]),(10,[(2,0,3)]),(11,[]),(1,[(1,1,4)]),(12,[]),(13,[]),(14,[(1,0,2)]),(6,[(1,0,2)]),(15,[(3,0,1)]),(16,[(0,0,1)]),(2,[(0,0,3),(1,0,1)]),(17,[(1,1,2)]),(18,[(1,1,3)]),(1,[(2,0,1),(1,1,4)]),(19,[]),(20,[(1,0,2),(0,4,1)]),(9,[(3,0,2),(1,1,3)]),(16,[]),(21,[(1,0,2)]),(22,[(1,0,3)]),(23,[]),(24,[]),(25,[]),(5,[(3,1,2)]),(22,[(1,1,2)]),(26,[(1,1,2)]),(27,[]),(28,[(1,1,2)]),(6,[(3,0,3),(1,4,1)]),(21,[]),(28,[]),(9,[(1,0,2)]),(3,[(2,1,2),(3,5,4)]),(6,[(3,2,3)]),(29,[(1,1,4)]),(3,[(1,1,4)]),(29,[(1,0,3),(1,1,4)]),(2,[(1,0,1),(1,0,2)]),(3,[(1,1,4),(2,0,2)]),(2,[(2,0,2),(1,0,1)]),(30,[(1,0,1),(0,1,3)]),(30,[(1,0,1),(3,1,3)]),(31,[(1,0,4)]),(2,[(1,0,1),(2,0,3)]),(2,[(1,0,1),(1,0,3)]),(2,[(1,0,1),(0,2,3)]),(2,[(3,2,3),(1,0,1)]),(2,[(1,0,1),(2,2,3)]),(2,[(3,2,3),(3,0,1)]),(1,[(1,0,2),(1,1,4)]),(2,[(3,0,1),(1,0,2)]),(1,[(2,0,2),(1,1,4)]),(2,[(2,0,2),(3,0,1)]),(30,[(2,0,1),(0,1,3)]),(2,[(3,0,1),(3,0,3)]),(30,[(2,0,1),(3,1,3)]),(2,[(3,0,1),(0,2,3)]),(32,[]),(18,[]),(3,[(1,1,4),(0,5,2)]),(14,[(1,0,2),(0,4,3)]),(2,[(1,0,2),(0,0,3)]),(4,[]),(8,[(1,1,4)]),(9,[(1,1,3)]),(7,[]),(2,[(2,0,2),(0,0,3)]),(33,[(1,0,2)]),(30,[(0,1,3),(3,1,3)]),(12,[(0,0,1)]),(34,[(2,0,4)]),(15,[]),(6,[(1,0,3)]),(1,[(0,0,1),(1,0,1)]),(14,[(1,0,3)]),(5,[]),(1,[(2,0,1),(1,5,3)]),(0,[(3,0,3),(1,5,1)]),(15,[(1,0,3)]),(6,[(3,0,3)]),(8,[(1,0,2)]),(1,[(2,0,1),(1,5,2)]),(15,[(1,0,2)]),(22,[]),(14,[(2,0,3)]),(14,[(1,1,3),(2,4,2)]),(3,[(1,1,2),(1,0,2)]),(9,[(1,0,2),(1,0,1)]),(35,[(1,0,1)]),(1,[(0,0,1)]),(1,[(1,0,2),(2,5,1)]),(20,[(1,0,2)]),(1,[]),(22,[(2,0,3)]),(33,[(1,0,3)]),(12,[(1,0,1)]),(34,[(1,1,4)]),(12,[(3,0,1)]),(14,[]),(6,[]),(12,[(1,1,3)]),(3,[(2,0,2),(2,2,4)]),(9,[(3,0,2)]),(33,[(3,0,3)]),(26,[(2,0,3)]),(1,[(1,1,2)]),(14,[(3,2,3)]),(33,[]),(14,[(3,0,3),(1,4,1)]),(3,[(3,1,2)]),(26,[]),(9,[(3,0,1)]),(36,[]),(3,[(0,1,2),(1,1,2)]),(35,[(2,0,2),(1,5,1)]),(3,[]),(3,[(3,1,2),(1,5,3)]),(20,[(3,0,1),(1,4,3)]),(26,[(3,1,2)]),(14,[(2,0,3),(1,4,2)]),(9,[(3,0,1),(1,4,3)]),(2,[(3,0,2),(0,5,3)]),(3,[(2,1,2)]),(29,[(2,0,3),(1,1,4)]),(2,[(0,1,3)]),(2,[(2,1,3)]),(30,[(0,1,3)]),(30,[(3,1,3)]),(29,[(1,1,4),(3,1,3)]),(2,[(0,0,3)]),(2,[(2,0,3)]),(2,[(1,0,3)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(29,[(1,1,3),(2,0,3)]),(29,[(1,0,3),(1,1,3)]),(1,[(3,0,1)]),(29,[]),(29,[(1,0,3),(1,2,3)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(31,[]),(2,[(1,0,1),(1,2,3)]),(1,[(1,0,2)]),(29,[(2,0,3),(1,2,3)]),(1,[(2,0,2)]),(35,[(3,0,1)]),(1,[(2,1,2)]),(35,[(2,0,1)]),(35,[(1,1,2)]),(29,[(1,0,1),(0,1,3)]),(8,[(1,1,2)]),(29,[(3,0,1),(3,1,3)]),(2,[(1,0,2)]),(29,[(1,2,3),(2,5,4)]),(8,[]),(29,[(1,2,3),(1,1,3)]),(3,[(1,1,2)]),(35,[(1,0,2)]),(2,[(3,0,3),(1,0,2)]),(2,[(1,0,2),(0,5,3)]),(1,[(1,0,2),(0,5,1)]),(29,[(1,2,3),(0,5,1)]),(29,[(1,2,3),(2,5,1)]),(1,[(2,0,2),(1,5,1)]),(29,[(3,2,3),(1,5,1)]),(29,[(3,2,3),(3,5,1)]),(35,[(2,0,2)]),(2,[(0,0,3),(3,5,1)]),(29,[(0,1,3),(1,1,3)]),(29,[(2,1,3),(1,1,3)]),(3,[(2,1,2),(1,1,2)]),(29,[(1,1,3),(2,1,2)]),(9,[(1,0,1)]),(1,[(1,0,1),(2,5,2)]),(29,[(3,1,3),(3,5,0)]),(20,[]),(2,[(2,0,3),(1,5,4)]),(29,[(3,1,3)]),(29,[(3,1,3),(1,5,2)]),(2,[(2,0,3),(1,5,2)]),(29,[(3,1,3),(3,5,2)]),(6,[(2,0,3)]),(2,[(3,0,3),(1,5,2)]),(1,[(3,0,1),(1,5,2)]),(3,[(0,1,2)]),(2,[(3,0,3),(1,2,3)]),(1,[(1,1,2),(0,5,0)]),(6,[(0,0,3)]),(29,[(1,1,2),(2,5,3)]),(2,[(1,2,3),(2,5,0)]),(1,[(1,1,2),(2,5,0)]),(2,[(3,2,3),(1,5,0)]),(29,[(2,1,2),(1,5,3)]),(1,[(2,1,2),(1,5,0)]),(1,[(2,1,2),(3,5,0)]),(37,[]),(29,[(1,0,3)]),(2,[(3,0,1)]),(29,[(2,0,3)]),(35,[]),(29,[(1,2,3)]),(2,[(2,0,2)]),(29,[(3,2,3)]),(29,[(1,1,3)]),(2,[(1,2,3)]),(29,[(1,1,2)]),(29,[(2,1,2)]),(2,[(3,2,3)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[5,7,8,10,11,13,15,17,18,19,21,23,24,26,29,36,38,39,40,41,48,49,57],[1,2,3,4,6,12,14,16,20,22,28,32,33,34,35,42,43,44,47,50,51,52,53,55,58,59,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [32,128,256,1024,2048,8192,32768,131072,262144,524288,2097152,8388608,16777216,67108864,536870912,68719476736,274877906944,549755813888,1099511627776,2199023255552,281474976710656,562949953421312,144115188075855872]
def stop_QM : List Nat := [2,4,8,16,64,4096,16384,65536,1048576,4194304,268435456,4294967296,8589934592,17179869184,34359738368,4398046511104,8796093022208,17592186044416,140737488355328,1125899906842624,2251799813685248,4503599627370496,9007199254740992,36028797018963968,288230376151711744,576460752303423488,2305843009213693952]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 223 223 134217727 23 27 134217728 (ofL [18014398643699713,281474978807808,4398046543872,68719477248,144115189149597704,2251799830462464,35184372350976,549755817984,8589934656,18014398643699713]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,2097151]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[26,87,1,6,19,23,16,12,83,18,31,15,17,104,29,47],[39,42,9,4,127,75,14,53,76,111,69,20,48,122,3,10],[32,11,22,5,56,84,21,34,46,92,110,13,2,151,25,74],[50,55,91,8,105,52,24,60,139,28,169,77,30,0,147,49],[65,79,51,135,138,88,67,95,43,66,98,146,7,103,93,124],[80,153,38,58,33,148,150,61,63,70,62,81,101,102,134,141],[64,119,142,143,154,114,211,140,96,149,27,36,86,100,41,228],[117,171,184,223,224,225,226,116,156,167,218,40,45,232,233,234],[244,89,123,157,159,227,229,230,254,192,231,235,236,237,248,266],[121,273,128,276,277,307,161,213,54,238,245,246,247,249,250,251],[252,255,256,257,259,267,270,274,286,305,306,316,190,206,212,239],[240,241,242,243,253,258,260,261,263,106,264,265,272,275,281,287],[299,300,337,353,214,216,37,71,82,262,85,268,269,271,129,130],[278,279,280,282,302,303,152,308,312,315,322,323,329,174,193,215],[221,107,115,120,283,285,288,292,293,296,297,298,301,304,309,310],[311,314,317,318,319,155,321,324,325,326,158,160,336,164,166,168],[170,176,199,203,207,217,220,222,35,57,90]]
def stop_d_5 : List (List Nat) := [[w2,w285,w19,w286,w18,w287],[w2,w285,w19,w17,w288,w287],[w289,w290,w2,w285,w17,w18],[w291,w290,w2,w292,w17,w18],[w3,w293,w2,w294,w295,w296],[w297,w4,w2,w298,w299,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 1 [527]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 6 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w4,w300,w2,w285,w17,w18,w287],[w290,w4,w2,w285,w17,w18,w287],[w290,w4,w2,w292,w17,w18,w296],[w2,w19,w17,w18,w301,w296,w287],[w2,w19,w17,w18,w301,w296],[w302,w2,w19,w17,w18,w296],[w2,w19,w17,w18,w303,w296,w287],[w2,w285,w19,w17,w18,w287,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 34 [10127254303029653970,12762982372595405299,8558744503813345783,2934314749174418718,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w2,w305,w19,w17,w18,w296,w287],[w2,w19,w286,w18,w296,w287],[w2,w19,w17,w288,w296,w287],[w306,w2,w285,w19,w17,w18,w287],[w300,w2,w285,w19,w17,w18,w287],[w291,w300,w2,w19,w17,w18,w287],[w2,w307,w17,w18,w296,w287],[w2,w19,w308,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 59 [9507574726313161227,8897211924269731127,10662698667501648716,796307535894921412,13652877480308725515,8701934951065941900,7]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w2,w19,w17,w309,w296,w287],[w290,w2,w285,w19,w17,w18,w287],[w291,w290,w2,w19,w17,w18,w287],[w290,w2,w292,w19,w17,w18,w296],[w289,w290,w2,w19,w17,w18,w296],[w291,w2,w285,w17,w18,w287],[w2,w285,w310,w19,w17,w18,w287],[w289,w2,w285,w17,w18,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 62 [8608552380662528781,843282341016367570,8080144530899186674,2123197950577812036,7655963391698585207,71922839]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w291,w2,w292,w17,w18,w287],[w2,w311,w17,w18,w296,w287],[w2,w312,w17,w18,w296,w287],[w20,w2,w17,w18,w301,w296,w287],[w20,w2,w17,w18,w301,w296],[w20,w2,w17,w18,w303,w296,w287],[w313,w4,w300,w2,w17,w18,w296],[w314,w4,w300,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 45 [10901282529369485794,8606911580955413316,2267406163542018827,940668752833476529,552645135]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w315,w4,w2,w17,w18,w301,w296],[w290,w4,w2,w17,w18,w301,w296],[w290,w316,w2,w17,w18,w296,w287],[w290,w2,w317,w17,w18,w296,w287],[w290,w2,w318,w17,w18,w296,w287],[w300,w2,w285,w318,w17,w18,w287],[w319,w300,w2,w318,w17,w18,w287],[w290,w320,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 10 [2106578481541357435,220262927]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w2,w19,w17,w18,w296,w321],[w2,w285,w19,w322,w17,w18,w304],[w2,w305,w19,w323,w17,w18,w296],[w3,w2,w285,w19,w286,w18,w296],[w3,w2,w285,w19,w17,w288,w296],[w297,w2,w285,w19,w17,w18],[w291,w297,w2,w19,w17,w18],[w2,w310,w19,w322,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 40 [13485880448487209741,12195568203370711660,921301812496805890,10516129480480442655,3276]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w324,w2,w311,w17,w18,w296],[w325,w3,w4,w2,w286,w295,w296],[w326,w297,w4,w2,w17,w18,w296],[w3,w4,w2,w294,w295,w296],[w3,w293,w4,w2,w286,w295,w296],[w327,w297,w4,w2,w17,w299,w296],[w328,w297,w2,w17,w18,w296],[w315,w297,w4,w2,w298,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 53 [10164903426368423799,5718289477127108493,3744496189404312048,2265862248347382591,16654148492168504567,13326221056099156976,3467829161030432543,154223620710348]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w297,w4,w2,w17,w18,w329,w296],[w315,w297,w4,w2,w330,w18,w296],[w331,w2,w332,w17,w18,w296],[w3,w2,w333,w332,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 6) (nx := stop_x_5) (decHints stop_P 14 [13563641114808641116,4080673290527]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7)))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7)))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 60 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w4,w300,w2,w19,w17,w18,w296,w287],[w290,w4,w2,w19,w17,w18,w296,w287],[w4,w2,w285,w17,w18,w287],[w291,w4,w2,w17,w18,w287],[w4,w2,w292,w17,w18,w296,w287],[w2,w19,w17,w18,w334,w296,w287],[w240,w2,w19,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 251 [13556101025615622667,12835454716052879423,4547390923611447472,3324169868569093050,122107508656587305,10663322942737105385,4920539274398699664,8102103079213482473,16301942288234201200,16437736090829202385,8616587390614991281,2813379916072099401,8122174248445944978,4953336844717636363,2466913470757610676,10055205065155253394,5240158908656290683,2056873189145545483,10050780356141653115,13232977855186956411,13309279570494766967,8871100932836640696,12996068524291485835,4939477204539586488,485181328251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w335,w2,w19,w17,w18,w296,w287],[w2,w19,w17,w18,w296,w287,w304],[w306,w2,w19,w17,w18,w296,w287],[w315,w2,w19,w17,w18,w296,w287],[w300,w2,w19,w17,w18,w296,w287],[w2,w19,w17,w18,w296,w287,w336],[w337,w2,w19,w17,w18,w296,w287],[w290,w2,w19,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 289 [13308630223589933175,8431262680379067143,1088478561348812807,5724126208808784113,8199032984531241852,13972272207895793436,2077847519755725942,8696945417789575415,8558942351588020091,6302001600501372615,2355918673795151735,12716910925399048370,528891534867431432,14101814384339500208,13874318847590030033,6302074350417020614,16920904448968355935,14689576162179924784,8914800131731577032,15116082065086394891,8608298529905670331,16572075769736181628,8595110781544832119,13671535901190622091,4303043996352563397,802215977848395660,10050762830821182236,6301577905487398592,13294476525603125079,492]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w2,w285,w19,w17,w18,w296,w287],[w2,w285,w19,w17,w18,w287],[w291,w2,w19,w17,w18,w296,w287],[w291,w2,w19,w17,w18,w287],[w2,w292,w19,w17,w18,w296,w287],[w289,w2,w19,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 264 [4970934959206002864,2933049185602224752,2473873872887375362,17721770216751957143,6853988152455070799,649174696129706928,16303638810504601161,16437738712214931189,12810209599693720433,161322711516755016,329451214531403895,6120962572194562167,4408503721890181234,2774066831619792530,8738189733917716334,12842871341124281495,4939072860269803515,5268691249332871819,11045402588646175202,2028726544032839236,15142922237113998457,2482082007669536544,32015742098]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w2,w19,w17,w18,w296,w287,w338],[w339,w2,w19,w17,w18,w296,w287],[w2,w19,w17,w18,w296,w287,w340],[w341,w2,w19,w17,w18,w296,w287],[w20,w2,w17,w18,w334,w296,w287],[w240,w20,w2,w17,w18,w296,w287],[w20,w335,w2,w17,w18,w296,w287],[w20,w315,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 269 [4770991252830639117,10037428944526357058,13972619567985899278,342770698122627254,931399387985786652,10049985667620452276,4918906420906291339,8199005097871681271,16081924047005007132,5244363459033348912,1048056440905909282,5240140153607850860,10055263327783451460,801840653851478047,15223368806328704861,879841700047852437,3518559490679770381,10036481913519291149,13893834387874568516,18239450146205928784,15361588069749052625,4399205520927748289,1012255223739863289,5833019192573300507,13956657491942775564,10433450076386996656,5832637338899188788,12739293223576734988,1]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w20,w300,w2,w17,w18,w296,w287],[w20,w290,w2,w17,w18,w296,w287],[w339,w20,w2,w17,w18,w296,w287],[w341,w20,w2,w17,w18,w296,w287],[w4,w342,w2,w17,w18,w296,w287],[w290,w16,w4,w2,w17,w18,w296,w287],[w290,w4,w2,w17,w18,w30,w296,w287],[w4,w343,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 217 [953421150873318715,944987588963399949,5823388579995651085,3697723253040942349,13597407461266635547,5310020004942500787,12751187877267817523,12749924798253030159,13884810615856413455,4670471463132007472,12806183744812724420,14775199049587700529,10659339940685626123,14461590623167974669,940510371682433995,2355958533604589780,11086748732601017266,2460025060728261596,3400160255146236853,2355893543585444594,4953336844594060578,12731878182023267508,107255676]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w344,w4,w2,w17,w18,w296,w287],[w4,w300,w2,w17,w18,w296,w345],[w4,w346,w2,w17,w18,w296,w287],[w314,w4,w2,w17,w18,w296,w287],[w347,w4,w2,w17,w296,w287],[w348,w4,w300,w2,w17,w18,w296],[w315,w4,w2,w17,w18,w334,w296,w287],[w290,w4,w2,w17,w18,w334,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 247 [11367684358883969819,12685244890251312585,2461155416220938684,13142796128911147547,12948428419553239280,8218954910193819891,2373713534078886135,17442380823789698591,13045558269430405920,5466413218465653280,4254506900310215492,2355580201067472793,4921269571213724450,5696502927691575371,10537055001566652365,16313807461550454649,12548068572855361089,535993738757341673,12732255730777167737,2374437206235345075,14394544612053332495,17560114643335180471,13491413332728167200,1294856219845682875,666778258188749691,8895933865017110299,62353227]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w4,w2,w17,w18,w301,w296,w287],[w4,w2,w17,w18,w301,w296],[w302,w4,w2,w17,w18,w296],[w316,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w303,w296,w287],[w240,w315,w4,w2,w17,w18,w296,w287],[w240,w290,w4,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 255 [18387951752641444671,3798587806960267025,15914555934391071565,5439024380230061275,14105409350024634235,17374663955636255491,3391761113933623204,17505807841772041423,17374873004855718175,8897763504601243634,8011920440743989043,13028268066976806086,1296391063347246285,12763055186091515771,13221227105864039095,8923809490218236795,13554492871708982139,14680551383154048955,13221385138513628091,4091440790810909499,5587977214102346615,13310308952979765181,2443398384401981624,13043986935086967134,65506203589344187,13039722327344844953,8409586862433285487,15914555934388861771,14105289955634531291,1948040828915776259,65450885923039]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w2,w317,w17,w18,w296,w287],[w4,w335,w2,w17,w18,w287,w304],[w290,w4,w335,w2,w17,w18,w296,w287],[w349,w2,w17,w18,w296,w287],[w4,w2,w286,w18,w296,w287],[w4,w2,w17,w288,w296,w287],[w315,w4,w300,w2,w17,w18,w296,w287],[w4,w300,w2,w318,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 252 [8078967250719214370,10682555782277854471,7448471611591033924,1968554035331800662,8970045601494029839,17418998925611221052,16789980302193402449,10683021504363372097,7448471611591033924,12758506093006494550,8582608767434158513,5840981478061054747,4094255249856353107,1114378056036594495,10175734722369884401,1960457497959166839,13238565033030763803,5888300045911046359,1979142351067858395,13026585745366824821,15064390447163471053,8624876499106248568,17676658257650522907,4542760873141450065,8843751864]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w300,w2,w318,w17,w18,w296,w287],[w2,w318,w17,w18,w296,w287],[w350,w300,w2,w17,w18,w296,w287],[w290,w4,w300,w2,w17,w18,w296,w287],[w290,w4,w300,w2,w17,w18,w296],[w4,w300,w2,w17,w18,w296,w336],[w351,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 201 [4986774907908240759,8599471191456286576,6571331440636573685,2453091818048271118,17831166477768714507,8576054993940898454,14002736221504763792,6581365498133035863,15255129055655966005,6573948364487741648,6032355745465047859,12954538022679934239,16536228491657813843,1089401752393571507,6304352538328506610,4259054918158308155,2180280903584058146,307533693129656176,1802504517423223]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w4,w2,w308,w18,w296,w287],[w4,w2,w17,w309,w296,w287],[w290,w4,w352,w2,w17,w18,w296,w287],[w353,w290,w4,w2,w17,w18,w296,w287],[w290,w4,w2,w17,w18,w354,w296,w287],[w355,w290,w4,w2,w17,w18,w296,w287],[w356,w2,w17,w18,w296,w287],[w4,w357,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 222 [13532107124567423932,8920429970640845771,13645378399760006071,4284983418859312012,17833081176968000396,8701930351367798032,14159242170596030663,13532115989068231611,13221367527806581707,6397283800024734555,13454425562528684919,8628071116232251591,4285082190321519805,12830486111368361851,1097517386748967872,10109429921969845458,143589287128446831,4735380008986362345,6794092975220868244,6134101751950784103,5406488604842908791,8920306274512712880,1862903494523]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w358,w4,w2,w17,w18,w296,w287],[w359,w2,w17,w18,w296,w287],[w4,w360,w2,w17,w18,w296,w287],[w361,w4,w2,w17,w18,w296,w287],[w3,w4,w2,w285,w17,w18,w304],[w3,w4,w2,w19,w286,w18,w296],[w3,w4,w2,w19,w17,w288,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 281 [4451650667074859187,5425435332127218907,8626560663356226736,2457587921933032247,8575385985408295483,536003437125138224,12849345221533931385,15879056525542689616,5439230628840831819,15212728222318148427,2464044088864912180,13237413895932245771,4018535451374060727,4273126491723382067,14612979817208066483,11719119039282989196,4588064067926623570,14581711982068765681,6489434241151736741,1086266203840404309,7740381131369151146,12781491375477829979,14900860468129015238,6148292103510274494,8897965303468461900,1102393550204772332,16135407337137295613,3676682610978384]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w291,w315,w3,w4,w2,w17,w18],[w362,w2,w19,w17,w18,w296],[w3,w19,w17,w18,w334,w296,w304],[w3,w2,w19,w17,w18,w363,w296],[w364,w3,w2,w19,w17,w18,w296],[w3,w2,w19,w17,w18,w296,w365],[w3,w2,w19,w17,w18,w366,w296],[w240,w3,w19,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 307 [144128449777258976,18244024934140672514,13632038987195464658,18067189066989551035,15209516015881796567,13533652475163687115,13509597720336535035,8929648005543080271,13316316980510281612,17926799150294743239,17420469724712595952,10024747862145757680,13767375422324522767,7792336468045924536,6390760703556323008,17005745062411245744,10037397793266584847,13170432963234532219,11568493272607210363,12811281826755611531,8897859041377107656,15059696842480742775,13170635031514336332,10060068867714823883,15059687655034628800,8902344860144618012,7792336468043529099,11280143501863421632,144678481635772592,10016512511040356032,1007329672543898491,10127907044607463734,13312375641279999116,1368]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w367,w3,w2,w19,w17,w18,w296],[w367,w3,w2,w17,w18,w296],[w3,w335,w19,w17,w18,w296,w304],[w315,w3,w19,w17,w18,w296,w304],[w3,w2,w285,w19,w17,w18,w296,w304],[w3,w2,w285,w19,w17,w18,w304],[w291,w3,w2,w19,w17,w18,w304],[w3,w2,w305,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 289 [12150724587401324,13310301335240507840,14988031236984975906,216461611601232131,3099894707522023726,16154429915220945725,6558078703665082706,1946383769339637807,365076701248838480,25786874948826545,1183039724306161683,362171562700284384,8587128767192309534,14193597874135232992,2101676687929378479,361901759765610367,11532252761006320844,11721933673116518362,6073420536414859938,13525076874453886208,48603439005617355,14143870923112948266,14251302787291347894,26165054544399286,1231367062873559733,10024004978400887056,9032851628516670331,15063601822485797739,7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w3,w2,w19,w286,w18,w296],[w3,w2,w19,w17,w288,w296],[w306,w3,w2,w285,w19,w17,w18,w296],[w315,w297,w2,w19,w17,w18,w296],[w315,w3,w2,w285,w19,w17,w18],[w291,w315,w3,w2,w19,w17,w18],[w2,w285,w19,w322,w17,w18,w296],[w3,w2,w285,w310,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 282 [13166937228193845525,1271644729974534933,5860119167719135759,5039865626357052849,11940926286932639658,15734540349587155803,8929771975836585127,1899572705408904315,4014876932284166641,17027214076482950421,13026620872749513595,17638995350893608647,6848896944572198096,19411717470187412,14640650462948270092,213170165844944,2810011542290437,2234385749106625216,360523325539107849,14740827816772886540,11529243614897000448,10516129722492985376,69790452780822732,11682933682385372674,669101333401183378,2101790553589641028,739451722320]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := [[w291,w3,w2,w285,w17,w18,w296],[w3,w2,w311,w17,w18,w296],[w20,w362,w2,w17,w18,w296],[w20,w3,w2,w17,w18,w363,w296],[w364,w20,w3,w2,w17,w18,w296],[w20,w3,w2,w17,w18,w296,w365]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 285 [2460172671890083936,13988357053636113920,508329588179381951,4957635965243297274,4191156037990251387,12991813118852803564,15059209548408768439,12989766620996416588,15056881885920083655,14683631152796040004,4304381023588770747,14104081869251003324,13563641667503506363,12951158131127466947,1435824828055367987,3453590130882641619,13813296588785914650,14284024646602899650,870388098118061152,5679251102369424113,3396543910489820227,7186549680558363314,1484457450040220989,2216019709018101011,15721803588094190127,17054231065813180126,6976320681905212620,11295322815166400188,1498923239127500]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := [[w20,w3,w2,w17,w18,w366,w296],[w20,w3,w335,w17,w18,w296,w304],[w20,w315,w3,w17,w18,w296,w304],[w20,w3,w2,w286,w18,w296],[w20,w3,w2,w17,w288,w296],[w20,w315,w297,w2,w17,w18,w296],[w3,w2,w368,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 298 [14966635819417271291,1012290420762000480,7754285211000837137,17271551699294830793,940423341906309312,13045919970060209676,12771658790645772495,15402606273345147090,12799495519980069113,11358343461938312885,13166789959251267485,15112340620771930901,12777085235212147545,1636418367163281717,6655367187317244691,3597649788636246513,5842631040754196243,11317883490649480685,17101774846387100573,13750355996274144565,12737045159546052310,13893516957148302287,914495486554464496,14212811544545250063,11368197139744141552,2300674178725567551,1989776974127690546,3332332853415777181,2449635145469055281,2446052308194303795,17122102642648224749,3444347894319]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_16 : List (List Nat) := [[w344,w369,w4,w2,w17,w18,w296],[w369,w4,w2,w17,w18,w296],[w325,w3,w4,w2,w286,w18,w296],[w325,w3,w4,w2,w17,w288,w296],[w4,w2,w17,w18,w296,w321],[w315,w362,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w363,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 309 [7402628832126778470,14690661105412193211,18139439350729610488,13528732379303229179,13480670549281340271,15832047611369208635,13526785475359792059,7402628823481629619,13505088823682841403,2297394184621634486,13452173767503039454,13640713593542727887,5587926505142083103,12257492084566137692,7275318200186659573,11599600772332277595,17748581636239989674,12254200094193749920,1991077137498829199,5500600912582417244,6194621812648171695,12803750237493731197,9021258845169776593,1962314863353518717,17560013997866204543,1979116039020690192,3742789374420917051,10160384708929712959,1120582080654964507,8146731319595840496,8614560317169406199,14678273211464387981,4304246057701523698,17820670173061561276,1960064724817984833,1263388274242818331,5536909595619228667,863730508]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_17 : List (List Nat) := [[w364,w315,w3,w4,w2,w17,w18],[w3,w316,w2,w17,w18,w296,w304],[w315,w3,w316,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w329,w296,w304],[w240,w315,w3,w4,w17,w18,w296,w304],[w315,w326,w3,w4,w2,w17,w18,w296],[w240,w315,w297,w4,w2,w17,w18,w296],[w4,w2,w370,w317,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 139 [3224844244025547571,8897789378540270127,13505088626680459537,1413066238116252,10050780287715635441,6921593783532410235,8902367877680603654,14754079352004937904,14294314836530928396,18087987721881907285,12752793023314332592,12684330901093352207,3315503375613415467,1713]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_18 : List (List Nat) := [[w2,w370,w317,w17,w18,w296],[w371,w2,w370,w17,w18,w296],[w3,w2,w317,w17,w18,w296,w304],[w3,w4,w349,w2,w286,w18,w296],[w3,w4,w349,w2,w17,w288,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 258 [13812676418112043957,12706910005080972115,13482570826787827723,1130503589991222195,482220741809418491,4304451733775646856,846883488609864640,6175908145807941820,4304380238671197531,4254701031696120764,38287954937229339,1859911564629864579,18050427651458427899,3777282701936153301,11946462828688069940,7740380788374706971,1248282878481215835,11597106683808495029,6676545063068766122,6132525008436570074,1382987077802217749,9028681428499079967,15754470108198685803,27415]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_19 : List (List Nat) := [[w3,w349,w2,w286,w18,w296],[w3,w349,w2,w17,w288,w296],[w3,w372,w2,w286,w18,w296],[w3,w372,w2,w17,w288,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 268 [13166936864384731740,16238321787872555797,1086266203840404305,6004236965624597162,11940926286932086609,1560455885404334939,1382621671537138513,2216151566366973967,2239187708448430929,6004236965624928931,11940926286932086609,6674609921632332635,3556554690190727772,13050892554522569235,12295092184431376053,5860119167719135759,6603885300759770639,6655249300705063275,67935987287003482,1558731574025974067,3681049166294094316,6175942876580164081,12768045474629374803,54088324326838]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_20 : List (List Nat) := [[w3,w4,w2,w286,w288,w296],[w3,w4,w2,w286,w373,w296],[w3,w4,w2,w286,w294,w18,w296],[w3,w4,w2,w286,w295,w296],[w374,w3,w4,w2,w286,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 293 [13166936864384731740,11653802972381450005,6587476919919401499,6581365633910051633,1374542783264929077,11944411624975784811,3556554690190727772,13050892554522569235,14601445367040358069,1103755001067821906,7735958989014382006,7717792785308070193,5737850794729757454,2264080219171547990,7274218431219222263,10305356965646872527,12699987513617613819,4540737914049836470,16226538949722452976,1636414960058456881,10305344526414320433,1374411367568726833,13165622872118073009,8212137388547322134,12704498350774417247,8500296979924301493,17316064536661718815,7740380832768678713,1101675532324740955,7735876971147250160,356803639108393835,6587459396612861531,107]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_21 : List (List Nat) := [[w297,w4,w375,w2,w17,w18,w296],[w297,w4,w2,w17,w18,w299,w296],[w315,w327,w297,w4,w2,w17,w18,w296],[w376,w315,w297,w4,w2,w17,w18,w296],[w315,w297,w4,w377,w2,w17,w18,w296],[w3,w297,w4,w2,w17,w18,w299,w296],[w315,w328,w3,w2,w17,w18,w296],[w315,w356,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 162 [1130931459688476859,630779976001194944,6861249371789274627,3675209681480698680,4134076567023500288,3728215291284764867,914240358739902687,12979247158082461580,14113419458815678972,14684965149054989768,4376315192917341115,6898107391732858011,8883646235496833033,12597118376149056,17298438322153828354,3665947706174771410,864016]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_22 : List (List Nat) := [[w3,w2,w332,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 60) (nx := stop_x_6) (decHints stop_P 58 [7369688437411608294,4842657235486533147,17596489060426781459,11435925009757752457,14014204317]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ (stop_d_7_12 ++ stop_d_7_13)) ++ (stop_d_7_14 ++ (stop_d_7_15 ++ stop_d_7_16))) ++ ((stop_d_7_17 ++ (stop_d_7_18 ++ stop_d_7_19)) ++ (stop_d_7_20 ++ (stop_d_7_21 ++ stop_d_7_22)))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 (LevelN_append stop_l_7_12 stop_l_7_13)) (LevelN_append stop_l_7_14 (LevelN_append stop_l_7_15 stop_l_7_16))) (LevelN_append (LevelN_append stop_l_7_17 (LevelN_append stop_l_7_18 stop_l_7_19)) (LevelN_append stop_l_7_20 (LevelN_append stop_l_7_21 stop_l_7_22)))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 157 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w2,w19,w17,w18,w296,w287],[w2,w19,w17,w18,w296,w287],[w20,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 175 [2021565517767269899,12745382718844177931,2369089177382871224,5238216060128333323,13527550973007562932,13312010348652513599,3044294967354991140,2461867154484435742,10036470281878118971,2169624561135143092,17653072100840456075,17392626832787173967,18329522126339316773,9162431770230518343,17724115686768122920,796693030008549259,15125355845460368395,1953215292820633077,17715330501613909103,1953296666293243520,13103239862910253071,15451633972694806961,236]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w16,w4,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w30,w296,w287],[w4,w2,w17,w18,w296,w287,w378]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 215 [10582369373840781835,2644213599344378402,2460005682756328226,16789980209563613039,8051234712497167937,16437734676824888392,13022968327789307493,2182872073460035760,3472750447534678514,1030080443728247739,16792111646060457410,1955169331447914673,7377498387570094626,12839211883646028555,1947648639118155952,4951693370326129527,3297364423260259401,12835904514080037922,795795858898973732,11580354]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w325,w4,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w296,w287,w345]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 155 [2428040649038148107,2468618205655110364,9803757711213507762,12852722630988532491,2202507273665454304,13527601275664531940,16437734676824888385,805546963663283813,8078967251080884798,10314285172257667847,8576054994166296110,5273084193699100560,2604402344886317662,13366929029855608703,224]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w348,w4,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w334,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 176 [2572155974552957451,2468618205655110364,5623654683959669938,2355578722098274482,136267496321859083,4304239516005178139,4749337797264491579,3890018554861741662,13555586712156980420,13976008789849518656,13025495566924431860,6858998943745487332,5452534562157710644,5538437618206526478,5498135224860232923,5452502676393380827,12806743893016816430,12950014550151850679,16433542113136982714,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w240,w4,w2,w17,w18,w296,w287],[w4,w335,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w296,w287,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 299 [15128227349674593147,5538436943077641131,5452535183413312475,13306759739555425147,1799948602663680695,17603518091516137285,17641150397930583249,16480014482267043025,6223781236761213616,1030105279666517325,15802090185028328268,17879302619165318731,14190874449313574952,14996144327565209373,130636282815696897,12502151964097884597,9244547190569087196,6006347871628942622,1970326714337063347,1081131714457998837,10446892885934414601,1043763858527755056,1950323491019365147,8194530083240742683,8246286294560387511,1095486586573953803,9651698680176113873,1981832014065678107,70035657450327949,1222570133377478927,4544411055618375951,13319632811982289107,11285029700544961396,13203555438373745079,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w306,w4,w2,w17,w18,w296,w287],[w315,w4,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 212 [12957548404223881399,12758658677776363697,13956953330826593009,13220873822247026125,4355457715444325169,2662106576914707383,4400284917931776829,15110658067233559507,3833989303760959347,1968554688133165493,17929888892792281975,17830048965281779456,15480903236192800016,63526140259601158,13279723099144444124,4823891782721841930,12702105551472014383,122406546489481996,6845749326004400155,6985331202442880500,15986861485585567515,14631264662600088765,12686360538014141211,63535378865]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w4,w300,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w296,w287,w336]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 213 [13551858610321617077,5729692690403750067,12482730168581288884,4259062860754006843,12949266146359279419,12506766168210529363,9604835182233564636,18261959665228987419,6004242601521569096,13524093321776274203,10444882489803488083,15640910365268702419,5589246547663582138,4363771695233577395,12951156670838083196,13532115989068233675,13527607647795641291,2297394167435457136,13218549536833194974,13677963919421535153,13640713593542727875,9064580393555005303,10193771183797552955,5436890710274766732,3403344127260601228,3881847]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := [[w337,w4,w2,w17,w18,w296,w287],[w290,w4,w2,w17,w18,w296,w287]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 215 [12858095653380403383,15885373717445915579,15255699774953700285,12338609859972678587,5425495649576755679,13529855306308367287,13599671012122433019,13508473121832418491,15411869036735346619,8337600484550719691,4476358967979621179,4286249334736768396,8419694421601287127,12613240307806946231,14631697158796848940,16090039704407170524,5426181632668907041,17912491153450711261,2736287772363231190,14644541861062606651,12948327992894586683,17644186200718828465,15933202862555557798,12951665394674367855,12807320162268995036,12805103541844491740,1066030653596565745]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := [[w4,w2,w17,w18,w296,w287,w338],[w339,w4,w2,w17,w18,w296,w287],[w4,w2,w17,w18,w296,w287,w340]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 275 [4734492953311268675,1965612005668363851,17416053864323029771,13218942640013030378,1977563999840728881,5480400995631172595,15874081441575931767,1963089892839551415,12805734075647864395,5421336370905998513,4228892154430271563,13028280407373316111,2182868457023646477,6864340212509551501,16479826918629503423,14112931638592930817,255861736214934708,16481684474456651987,13669771585061162240,5458623147487113444,5425646488967168111,845347745537768478,6409662685698591547,3582458602553425331,17526729606419397495,8628068179270912795,4286806565400072463,13020953140721868231,1005342542362538932,936729]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := [[w341,w4,w2,w17,w18,w296,w287],[w3,w4,w335,w2,w19,w17,w18,w296],[w3,w4,w2,w19,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 265 [12356482699150756731,15887377377047301516,4272751168221564300,4840889372607520331,12987049560784482671,4878589458329612772,13453576675335550092,15620949716388098276,14471403591265727668,13021231265809223092,13901715830471910577,487021012341735431,3099233040917315692,17367289746358972930,16154430198774759442,12808427676044887763,14987997276638219976,14617227400905272586,14679144021390112233,12424042770598767642,3530557202613584655,3110336645101759658,18316048021100176058,12424024001354706146,10002229867144990255,12902579298185816479,14857137825335945762,13747446972105814474,1498824]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := [[w306,w3,w4,w2,w19,w17,w18,w296],[w315,w3,w4,w2,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 182 [2455221239153408876,3392038452389941797,12808731135306305985,11246767133683608600,2239367899533500013,1382987077802218832,1231369270573309983,1382987077802197264,162053749405223592,2450556517020518080,2450717618844381872,12808460662085452320,14684831881859108552,50098972710193920,1093812913783377072,229416059478802446,14684846879876317185]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := [[w3,w4,w2,w285,w17,w18,w296],[w291,w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 256 [9683794929218904605,5289079755348140607,2116804679297270886,459968251811536226,4761141957838593835,3269338873014141675,18199803028548647938,619799123761777148,9922606010127101192,18224733033486528683,4937150299233119049,7073751764601683040,3100405271742128738,18207983120534219581,11189965933191578320,10838227392319967778,6946437325993821796,2581192744609079869,14511196279774651428,733137099421949903,18203808396839964271,296004942857]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := [[w3,w2,w19,w17,w18,w334,w296],[w240,w3,w2,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 212 [17601210015300862195,8902292930284178496,8893554792745372539,18357814752761590799,1027089267550326774,10037463224640544747,17380209818068366879,7059591338467070885,13236715604776053572,14391451531993462962,17040244729473185726,5528719172962098299,13123361686804741023,17040435711314475191,8139912998726909932,16768809131694339855,5484394317499780784,18358837864840019215,14900076628585249600,1112658550333987838,5508173989353157703,5724346772524596107,6583898922673926395,7059602180910134469,5671241468235158923,8902295627380769931,5535193073808276460,8489937714447]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := [[w3,w335,w2,w19,w17,w18,w296],[w3,w2,w19,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 181 [14323630716112848576,13866156643210495687,17367799156617037047,15036865066743862045,12964753660306377434,6545158477182710024,15060422666185160109,12482521177531657482,13840406825772178131,11271417626874613737,3529168221659491342,6850481783300095169,18212872036598783770,16355603458109983751,10085740932077916076,3144254421597798314,3454526871217173164,16355416246444533438,17411462608906809802,7862934805111999472,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := [[w306,w3,w2,w19,w17,w18,w296],[w315,w3,w2,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 191 [1543729088657020613,12809833763510882684,2025517783902546709,12771863270780909749,7878720811066024440,1217891986236584814,1393214645714878961,7745447985917547285,3870802788415123803,3544732423083700529,14628324684186040000,3101221473544334350,12739499292112199712,14766193502664641724,7983474965426737291,16212044740147084464,9208753059401612063,1210356353330573584,282795404008734464,54777662411]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := [[w3,w2,w285,w19,w17,w18,w296],[w291,w3,w2,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 229 [2591612538326876646,7594799767875249862,7241759572174988438,788895477805090310,11515644191453655149,790592273637097140,18229476204236299248,16937684949092048832,16952389669241366708,12979966695843193410,18161325131856912334,13863874521494514500,12612260575119961510,12978265590660712801,2514735000147913480,6338359381022108002,14972604124141872767,17341602535403599007,16292598639982356971,11514031566264120417,18500308928]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := [[w3,w2,w19,w17,w18,w296,w338],[w339,w3,w2,w19,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 209 [15058432877423964435,11911927055467121484,7817101593084210495,13025276447839567852,14389336371900168120,5239070947071150014,18360822415087286452,13180669328231801885,14577133814753970104,2052494068697321716,10055238313913945932,65511961327823995,2234418192687046508,4521635930326876392,5484274595913853697,2300348871159319823,16726162507616544950,17723950455819057330,3548481221044598815,441224652870355788,627206189989806129,7059594445925692420,13747159490943045872,6420664]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := [[w20,w3,w2,w17,w18,w334,w296],[w240,w20,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 214 [18383625476186962975,17951279893705386993,6742721879038881217,5747148580073988907,15272268320943882744,17713560990720717310,17435179854758803185,6913587414621352251,3877949830421475827,3877934861433134385,17515485207827799345,13829987102818823552,1395334335142637375,1428799903039233521,13055765316329938923,1105024396091669331,2239275271655440088,4746531628801528159,5979970604847059455,2264164307249837359,17964808292344913629,18362674268687912913,5977916308729442130,15373970698228135215,6707290709534399838,7776990799655719699,3527517]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := [[w20,w3,w335,w2,w17,w18,w296],[w20,w3,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 204 [5833585509874863901,15546759180580892667,15068254719402922225,1420058165730467761,4255001495571853519,17524320954066358517,5833585621042400336,5833585938797761804,3877819247274299148,1107339123092558017,1521355839449141077,1103649437710872844,13920838400800256197,14055554994111372480,14320543153056919804,1138338655527289116,14032309119190053107,6673607994271412476,11320815389385018525,11343656776992922907,1233128549110300987,2073784349903785932,18003657080275999263,1138462912878177185,15907219782871523832,197935284501]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := [[w306,w20,w3,w2,w17,w18,w296],[w20,w315,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 198 [4274955520465444625,7716275912560285025,9293194416922710495,15073921038885664213,142377797016457973,7727452390749396029,4439771963014863677,1564642248074809375,6472158449925476659,8859391164987848027,7735949800902955867,13815671445508600113,16211586334845788354,18095094952338902030,935537059350499249,4270852798647683871,14802786484048937167,12751958891830939596,900995970285751055,1085585062118560093,1100846499528368373,873155079023943934,4517382757537086657,14754087102890839820,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := [[w20,w3,w2,w17,w18,w296,w338],[w339,w20,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 208 [4563257063823233567,2448322044027125429,15140982056748801517,3652748197622653433,1393052582073674545,15219315544451575089,3898377548483647957,1361192307972465467,15209602703066075923,18364043128159965941,15409681772118741888,6709469624999449333,18091183316243516430,15042251235276491819,1373810302760345836,18361471049966030604,18220673306741248896,18363462578724588981,18089936278441032610,15947190259629755643,1382943654405000412,10589602178950508812,15075184854215307020,9631189]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := [[w3,w4,w2,w17,w18,w296,w379],[w3,w4,w380,w2,w17,w18,w296],[w16,w3,w4,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 282 [6937342873183347238,7350937159194404379,162765733824099938,10530172539542577186,79393873825403243,14894753080051278512,11514064877933999263,13743213671118520365,13862684531186768714,16574309016302224995,28857801078564498,12823545162612351531,153159780427534994,14424188174241220651,5381990162629498895,5674171117201400475,1059647522470987904,11248234479154118808,1910055567040254364,7761420813482598168,1635417042698637755,13360942873244402961,89342790]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := [[w315,w16,w3,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w30,w296,w304],[w315,w3,w4,w2,w17,w18,w30,w296],[w3,w4,w335,w2,w17,w18,w296,w378]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 246 [11837323662790400,5262086798118628198,914244675953492995,1648335127929336059,12806720124903032064,1085678401868970849,13565641901615903,10466243759093558288,11639475960707879231,17506074638581494520,1007592469418877434,17298373594487062586,13380206276976021714,152841058418458633,1157426023591054512,13632132395435037152,1084157914191687692,3099303409661010028,576736739033526786,405569471136074286,12683543937556618756,1134819191653608703,48]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := [[w315,w3,w4,w2,w17,w18,w296,w378],[w3,w4,w343,w2,w17,w18,w296],[w344,w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 282 [3110586977218444032,17622817272821916162,14627712419758103053,18090536795160771328,18086680210571262720,14275603901800186107,7370535050577471075,7071409899327387236,15429927305913479638,15140297260017459729,3283500941719445025,13242161024530594228,10762368081682617023,10463263902640981300,4351395674662346420,13971983665511865846,2747796873688343491,14969912122176316086,5386229007680548255,18098835693845085083,5072344458819937916,12823549285709348710,7111735921680656674,18108620834687928674,11435941063948967468,17269716400636]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := [[w3,w4,w2,w381,w17,w18,w296],[w3,w382,w4,w2,w17,w18,w296],[w325,w3,w4,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 300 [7366875669162501670,2442669973976684137,7359492441571812962,3528960162808401707,3269444169537612610,9821997520326215966,10515837894485275407,11189965933428454445,3136429690482389688,13009206757201792692,2582361140113467470,7369688437409866706,15142832727567787547,7735826890600688403,13018598875295045909,4407764912316789721,2604156169556842018,6001422232106188068,13396881863713560660,13266374946566916246,4576082799157168577,17494383321056570241,12446660425051515393,12432376626912346895,3172824120465957560,1439203518976356352,11956669124]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := [[w306,w325,w3,w4,w2,w17,w18,w296],[w362,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w334,w296,w304],[w315,w3,w4,w2,w17,w18,w334,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 303 [9019421132699269164,17494514412902543906,3191243176250826556,9422735312755482493,12136476535741356909,3712576039840932597,2268999592898805117,9500411023115548624,4552641682397496000,13669478335346963390,2160618668398197427,17388182386338904997,12776495656128691190,1509749121562688947,13032767840911970107,15803657879024884410,1142591544994290356,11289202289065917884,1081141052370065857,6853006198066462960,2255212337289031962,1449899729238614348,14132098117777405391,12979263170954747124,5899576608716076985,8906785228847882524,17526523740897786545,2255681149673414464,18167315021649887476,1852320986141344065,11171664529916144507,12911727201643639195,12811365112626756025,1005533848306565372,2248388096498012634,1679784510158213428,16081247611186908657,3409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := [[w3,w4,w2,w17,w18,w363,w296],[w364,w3,w4,w2,w17,w18,w296],[w3,w316,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 305 [15785872242870255867,18278892619405390511,4360548921038832576,18143297534698193840,12752804022093365727,36064166108377098,12815862246602154207,11170854088248138426,18278944857769762688,15811285264062471083,11169168811900305453,9996496571551230891,11800488456129022640,3144579851956107835,12882213767340008061,1005079924383521705,3218837482492840475,12365526120138538411,12809356756855697166,12297847031350443949,17451233016643959323,3448388387653932061,18060049282942810802,12815856615980498210,15356697215894624954,13669937641041013723,12370029717638339501,7391222973829135034,2442685986190551225,12981822268592272939,12370134258194473576,10084999865334362507,18203489641476783275,2878057355]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := [[w3,w4,w2,w17,w18,w296,w365],[w3,w4,w2,w17,w18,w366,w296],[w240,w3,w4,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 287 [6678188833867745884,13410499965680029659,13923902761925331617,12818403367589989370,13456491645600922317,3038571493692600570,12330206431606915770,11288748743813304747,13456714720055839153,11735732800670360573,17362415461008792364,12365742161541114795,2283342272193477291,15806591315626515548,9491402199065668444,2197821505587151423,12750849429095780272,2317947167914916621,2139609886823154352,11279740474575551915,12383493286173280696,1006604008428383229,11169168420831615819,9996496571551230891,1268918455208970928,1373370223525224364,16075628011632814865,15496605873852313697,2238810121780949236,1769722590694022989,11199128922114168975,1434164091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := [[w240,w315,w3,w4,w2,w17,w18,w296],[w4,w335,w2,w370,w17,w18,w296],[w3,w4,w335,w2,w317,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 239 [15633626764602121713,18424524394857626571,3170847160988799409,16090576545991558671,15129578451008542128,14318830808591048516,6851599397239110068,482190313079576006,12706376350837895227,142725783442546563,1130562869840031995,12467020295108374019,86923737185685752,17689105998729465144,9260950609796453776,9228774682943623085,10444851337056733128,13238326338783503,6945784135913833200,3386849718904555456,18088056996661370913,7710919031393554352,5013794501694608,12767145359570569936,6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := [[w3,w335,w2,w317,w17,w18,w296],[w3,w2,w317,w17,w18,w296],[w371,w3,w335,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 264 [470209866515204192,12695365887281262936,9228773041360795317,9872648150720204830,9242371680470859883,13068132270870085720,12707892084447859541,12768045460953824015,10818260246946940934,2442684886606563686,16999761580384805419,4774539736891121540,14549804371778101858,17294332869282056351,15010763466969278482,13295716940116925697,7714094813030768515,1564638812100973488,7748444829665198387,152902490239973504,6347882178060596616,38287954937231368,131]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := [[w306,w3,w4,w335,w17,w18,w296],[w315,w3,w4,w335,w2,w17,w18],[w3,w4,w335,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 271 [8965912571660277013,1391952127182878012,6557777686504126488,1982067626311268026,1130679508324614144,6595524965838634499,9225676649740833555,1766475160847681544,5904224744335507584,5905716599600455296,1175580790073799470,3529420363762958843,17667674666642241616,2248737902329722193,14704123712382508853,17417047129835740297,14395131447312342149,1117754132501408901,130357817789971331,9331490321684034248,3399241908563130475,9259828673126689558,15472917356942373120,1498716273084090]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := [[w3,w4,w335,w2,w17,w18,w304],[w3,w4,w335,w17,w18,w296,w304],[w383,w3,w4,w2,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 227 [13093390548924178012,16236010749595858614,1564638812101809489,1531786338682597683,7129500933745367889,9836797638687282735,7735894825321567067,12690722615518245169,13266338556693601446,18090872294120483329,70667480107519920,7129974362392233992,16129375921253511531,9800618556386707376,12234777986382566080,7758598225761865498,1129420169159974671,14679126063728730803,14603707680832631034,3171694332800150058,1439203518976356352,191087004356]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := [[w306,w3,w4,w2,w17,w18,w304],[w315,w3,w4,w2,w17,w18,w296,w304],[w315,w3,w4,w17,w18,w296,w304]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 235 [6580063694683968789,11271684362033257297,13428415867352931388,13050891991463957942,14601445367040358069,1036095453540997970,1636418941420245851,11285045128702051091,1759648786269833928,13457875830991024376,14704167900630790577,18090872261854605439,1005463199687865328,1117037978564435867,12883874117156474758,17730532284281353212,9259544734740283488,70716863281660032,4588112129418870779,1130942274551382188,18090874907525099771,3218433298732577776,436717414293178496]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := [[w339,w3,w4,w2,w17,w18,w296,w304],[w384,w3,w4,w2,w17,w18,w296,w304],[w306,w3,w4,w349,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 216 [9928687683569880476,12325780537551681708,10197661576123745976,1503310420483476780,1152974491970391985,9847980355066578495,8906899307361966977,1373345830221290547,12110578639651672449,2174268359459271041,3538354633526271761,14034560312993197105,11649430912813960692,2671713662648333100,10377054213726223634,17371677963218450097,9053865557317752349,1248994295443990234,139949231778026933,7745447349791849898,6985374024290480475,32016]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := [[w306,w3,w349,w2,w17,w18,w296],[w3,w349,w2,w17,w18,w296],[w306,w3,w372,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 283 [3099023095690019173,6512732187173409045,7052374458128471473,15734499653598654811,3681049181957461415,5843087751500642977,11537961873054596443,1248433149291747290,6587379853812457713,10585185783098291642,2442738762676324710,2748361431805244971,3176423032979110182,18203185342338851569,13059050642950803401,12777017120409082899,7716268546906352405,7052374448457756895,3526619220935782749,5842643558473005629,11653804226554280539,7727421859902511643,17571424051497098045,1230948576437581057,11940926286931748367,825322331]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := [[w306,w3,w4,w2,w286,w18,w296],[w3,w4,w2,w286,w18,w296],[w306,w3,w4,w2,w17,w288,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 281 [16073652030234018069,18018639418811611233,15866114372743317021,1238875146950881618,6511261417153192415,12255193279723058449,13165628226504079899,13054997028058371510,16577487536158759765,7735958989014382000,13952421902373630257,1569141408221828549,1005928478733549809,16114156267340115195,7755462930202301009,11597554158184503823,14042719455257579999,6850381711179919122,16498570874952556023,13913127853277058911,6584789966032802133,13047312270406840593,1563134320127448509,6641702908170842075,1564642821922989514,1991077706884919311,3556554439576904026,6175942875153637139,1394724319125394259,221545776442731283]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := [[w3,w4,w2,w17,w288,w296],[w306,w3,w4,w2,w17,w373,w296],[w315,w297,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 273 [1568872465529835356,13456709291101392859,17710299072545276154,3602773237998300173,15794673304785342943,2246225289107125023,12330206431613885939,18278944730612765099,4250750219860302763,15369960184529728863,1467808514246532116,12779831531719827953,1006186571532475894,9053856760616522556,1382987078479188314,15399247579119754154,6330551176892102327,6985383546606433627,13094879381972802318,17310433719868396310,12736452990689359645,16106227741094894988,12686561536522060913,15987158406003752127,17758220825543172043,14695521616234315968,18090344848586563579,16126226835396497328,9241935512023988081,15982111647326408478,584128889053]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := [[w315,w3,w4,w375,w2,w17,w18,w296],[w315,w3,w4,w2,w17,w18,w299,w296],[w315,w3,w4,w2,w17,w18,w296,w338],[w356,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 252 [9225166454626695936,949989866869883424,12685707781701951305,14632108306449772047,436653518178946992,2159601226211327279,17896194368417531975,5713968879596227597,12790692961620872327,78966992939037497,8205295716501757872,12811389577860431385,1102687053912503548,2446660572893119708,8897876241790487576,1957970208108327835,18091290428995846367,9486584061266801137,12811389576024101251,7089255151730980092,4797057520616202082,5072344458819953218,12342431203652972390,14606483238511449259,13018586876789830815,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := [[w3,w4,w357,w2,w17,w18,w296],[w358,w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 229 [4274972930783649372,1383127814996971797,2390092975212289116,13050892019546894689,11244909046458136253,15396588157367430188,12942029066295752114,11194173496445086554,12347378543445630129,13669291125608989011,4328824655226256822,3653176946188817331,15977287906737135890,12338089660966179122,4157274616019761843,3536382281454136444,14033554116509962203,16227257536119311346,1383127959017085745,12903729868252758239,1239265275140551485,15793239005332706267,1310823749839]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := [[w3,w4,w2,w385,w17,w18,w296],[w3,w4,w386,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 157) (nx := stop_x_7) (decHints stop_P 235 [14065044173687014015,17473926126538668819,17298088640180771623,2390060231519375143,3592637728764867249,12370042430223468563,1743925749326131987,3304256316388489347,1851994548204157363,18280977146355045276,6643153106707143523,6035169931754765693,3592583238743299387,13078470205711435795,16236130527509615122,15569843155220945745,12886394661196598775,3250949475281103637,1417331900619011373,13086201394260194715,9589196437610421077,13670322295759669329,825789878]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := (((((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ stop_d_8_6) ++ (stop_d_8_7 ++ (stop_d_8_8 ++ stop_d_8_9)))) ++ (((stop_d_8_10 ++ stop_d_8_11) ++ (stop_d_8_12 ++ (stop_d_8_13 ++ stop_d_8_14))) ++ ((stop_d_8_15 ++ stop_d_8_16) ++ (stop_d_8_17 ++ (stop_d_8_18 ++ stop_d_8_19))))) ++ ((((stop_d_8_20 ++ stop_d_8_21) ++ (stop_d_8_22 ++ (stop_d_8_23 ++ stop_d_8_24))) ++ ((stop_d_8_25 ++ stop_d_8_26) ++ (stop_d_8_27 ++ (stop_d_8_28 ++ stop_d_8_29)))) ++ (((stop_d_8_30 ++ stop_d_8_31) ++ (stop_d_8_32 ++ (stop_d_8_33 ++ stop_d_8_34))) ++ ((stop_d_8_35 ++ stop_d_8_36) ++ (stop_d_8_37 ++ (stop_d_8_38 ++ stop_d_8_39))))))
set_option maxRecDepth 16384 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 stop_l_8_6) (LevelN_append stop_l_8_7 (LevelN_append stop_l_8_8 stop_l_8_9)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_10 stop_l_8_11) (LevelN_append stop_l_8_12 (LevelN_append stop_l_8_13 stop_l_8_14))) (LevelN_append (LevelN_append stop_l_8_15 stop_l_8_16) (LevelN_append stop_l_8_17 (LevelN_append stop_l_8_18 stop_l_8_19))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_20 stop_l_8_21) (LevelN_append stop_l_8_22 (LevelN_append stop_l_8_23 stop_l_8_24))) (LevelN_append (LevelN_append stop_l_8_25 stop_l_8_26) (LevelN_append stop_l_8_27 (LevelN_append stop_l_8_28 stop_l_8_29)))) (LevelN_append (LevelN_append (LevelN_append stop_l_8_30 stop_l_8_31) (LevelN_append stop_l_8_32 (LevelN_append stop_l_8_33 stop_l_8_34))) (LevelN_append (LevelN_append stop_l_8_35 stop_l_8_36) (LevelN_append stop_l_8_37 (LevelN_append stop_l_8_38 stop_l_8_39))))))
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 105 = stop_d_8.length := by decide +kernel
def stop_d_9_0 : List (List Nat) := [[w4,w2,w17,w18,w296,w287],[w3,w4,w2,w19,w17,w18,w296],[w3,w2,w19,w17,w18,w296],[w20,w3,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 253 [12968747395926474507,12734577808698498059,14191048374010245300,5702952073194065675,17464702002100761779,13541697904811737061,5428232524135102452,14030613768982220639,14009611860844917430,7800734586539263683,3102536507341587564,16336260277835314782,16336260277804904896,12894299288087964512,8000351082171714351,3428966450594788849,11182073260412162507,3394696276051375862,14640952468530049787,2044191038766363377,16629892636376591468,17423072029019529904,8058336248826523489,17423071680433977078,2047290008811779681,2067991358680005423,2285565951920425775,14816327568531900406,18218485241679238015,9209178427620314496,17874566965017551859,9216890619836522437,12030344996864365309,17955712060776380431,3442430236824178629,111554791929]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w16,w3,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w30,w296],[w3,w4,w2,w17,w18,w296,w378]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 252 [14030449227531183042,3284865519305417398,8027149240564926898,7574599249571046955,3127304911298389142,13741768254393857550,11515339647162577230,13741867090937945780,14276018939122049506,13143373921384146467,11181078447519392434,9178874496869277227,10312239367714121249,7074469923288365490,1021187503748322002,7068389041350516379,7234550556300549675,7366805025490093046,10820790284937734955,3208239603673332988,11485909842685157164,18203490231250643782,13036601271818527449,1021168442287496014]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := [[w325,w3,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w334,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 200 [14107075211470201794,17753886780163842739,11178736244254495288,16336295463156592308,5721337774454939232,3126310363384735339,14972514015641777758,9921300203686507679,13009206757201792692,1118286956703316046,1145027075880510452,14861663544980127156,4603791267508517555,5756713097211281374,6268643324127559922,13281093155927160911,13454129140218325437,15846905943381995186,3358556255040509103,11240311338615024369,15793468574245182222,13381513749215425711,12342396115590168537,17432126160381]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := [[w240,w3,w4,w2,w17,w18,w296],[w3,w4,w335,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 214 [1152265821842818831,2440792525330101191,16839718493746064049,15852015022893095600,16140335553064049453,1094970644213969441,1106883824508272311,16842819459322679063,12175216837835845873,13654796394524514959,5701165545697492414,13668824936340586169,12618152743161286889,12465313861623986621,8953991421388050395,2158402086021612591,17887245434805129058,12500940297589455938,8953991431148318076,17489874492376544303,3103824224238072349,3446643974754971839,18075495694785968113,1734721895675138322,10446397499520513423,15635681760131256568,17946754206555216671,12247995603981806992,10446398048127441137,10005045285316267949,8900376]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := [[w3,w4,w2,w17,w18,w296,w304],[w306,w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 220 [14424920217841315740,11277851055076705017,430146113672693807,17883579288221396892,17514361478323149954,2240805312409267990,14335819227092481018,11470935170503406351,13775157719103910136,4585226545781153634,11092857793352280822,8045117165448383135,18392687658802740703,11669611823056175009,11673118218144317247,17492761880639258413,17992671965532798921,4354390364059925819,17635862029746169647,10600893115476342363,3297466361381464875,18324899080883847019,572409132802265026,11212709568718553085,17786737400718716716,3417514096741805426,8284045163294291671,8284142185137778541,3392440881367692785,17370418684880741628,14049452935461478229,8010875637378249067,14050754869909676798,5747423033268958559,314660350]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := [[w315,w3,w4,w2,w17,w18,w296],[w3,w4,w2,w17,w18,w296,w338]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 206 [15607503620321131723,4746560377197550781,18041410154651412576,15906107906352597890,12911817451003419522,15982111567725891465,14689949012686790091,2273716045562629085,7348308552176314107,2245320528227065291,15982020670430655227,3674286208742050781,12746928185320368376,13681018528633576924,13744211470482798732,1142539090125739006,17495709528100688892,14789588891803139959,13622811370599733939,15846770662773882545,16957163008192495595,12334230367018857791,18280304390515636918,18010224840278913468,15848727478830615537,15793238849074600859,12887824229698747343,18274371424965344509,3739]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := [[w339,w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 105) (nx := stop_x_8) (decHints stop_P 103 [12364907173782568141,12878803738006704703,17437281536473213806,3290851624687086571,15686844268162691035,14823031782140668351,13672037519827197135,14770918921279951337,13740939542058232600,18354453936103358141,15688779346355271861,15688773209996454335,16841451990401739199,15318992]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := ((stop_d_9_0 ++ (stop_d_9_1 ++ stop_d_9_2)) ++ ((stop_d_9_3 ++ stop_d_9_4) ++ (stop_d_9_5 ++ stop_d_9_6)))
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append stop_l_9_0 (LevelN_append stop_l_9_1 stop_l_9_2)) (LevelN_append (LevelN_append stop_l_9_3 stop_l_9_4) (LevelN_append stop_l_9_5 stop_l_9_6)))
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 16 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w18,w296]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 16) (nx := stop_x_9) (decHints stop_P 39 [17487727802269630012,15184536727923081107,3142152735855661746,5736211732313062223,17320638503693526271,16571472427586825493]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 217021539318411168
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [17, 15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 8) (p1 := 12) (p2 := 13) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127627__k13

theorem PEqualNP.Outside.V_meta_127627__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021539318411168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021539318411168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127627__k13.upper, PEqualNP.Outside.V_meta_127627__k13.lower⟩
