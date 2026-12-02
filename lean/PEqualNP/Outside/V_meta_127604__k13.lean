import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127604__k13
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
def w1 : Nat := 18229723555195321596
def w2 : Nat := 14757395258967641292
def w3 : Nat := 868082074056920076
def w4 : Nat := 17361641481138401520
def w5 : Nat := 10127624197330734220
def w6 : Nat := 9838263505978427528
def w7 : Nat := 4919131752989213764
def w8 : Nat := 5497853135693827148
def w9 : Nat := 1075813776603614958
def w10 : Nat := 18374966859414961920
def w11 : Nat := 16208139425533583598
def w12 : Nat := 16204198715729174752
def w13 : Nat := 17216961135462248174
def w14 : Nat := 1012762419733073422
def w15 : Nat := 17149969068787297792
def w16 : Nat := 1224997790627664128
def w17 : Nat := 17294086455919964160
def w18 : Nat := 1080880403494997760
def w19 : Nat := 3674993371882992384
def w20 : Nat := 18422818335611355050
def w21 : Nat := 3684563667122271010
def w22 : Nat := 15982393049595305420
def w23 : Nat := 6124988953138320640
def w24 : Nat := 18432388630850633676
def w25 : Nat := 6144129543616877892
def w26 : Nat := 13522827173100698538
def w27 : Nat := 17940362863843014904
def w28 : Nat := 14178673876263027908
def w29 : Nat := 18085043209519168250
def w30 : Nat := 723401728380766730
def w31 : Nat := 14699973487531969536
def w32 : Nat := 17197820544983690922
def w33 : Nat := 17506321826814554866
def w34 : Nat := 12153149036796881064
def w35 : Nat := 2459565876494606882
def w36 : Nat := 17339123139398922400
def w37 : Nat := 18414373957459050380
def w38 : Nat := 14738254668489084040
def w39 : Nat := 17307597460963651632
def w40 : Nat := 4923635421337109588
def w41 : Nat := 18441958926089912302
def w42 : Nat := 66992066674950382
def w43 : Nat := 18394107449893519172
def w44 : Nat := 19140590478557252
def w45 : Nat := 5787213827046133840
def w46 : Nat := 15914838024376868060
def w47 : Nat := 18397485201154441040
def w48 : Nat := 1083695196212432650
def w49 : Nat := 16927600444109941482
def w50 : Nat := 18429010879589711808
def w51 : Nat := 13455272147882261178
def w52 : Nat := 18388477864458649392
def w53 : Nat := 57421771435671756
def w54 : Nat := 67555025218437360
def w55 : Nat := 12316969972951591662
def w56 : Nat := 17365019232399323388
def w57 : Nat := 12320347724212513530
def w58 : Nat := 14770906264011328764
def w59 : Nat := 14703351238792891404
def w60 : Nat := 13889313184910721216
def w61 : Nat := 3472328296227680304
def w62 : Nat := 15625477333024561368
def w63 : Nat := 14916149568230969088
def w64 : Nat := 17269879238550024106
def w65 : Nat := 10342674360942759816
def w66 : Nat := 2353729670319055018
def w67 : Nat := 3673304496252531450
def w68 : Nat := 17364456273855836410
def w69 : Nat := 14468034567615334600
def w70 : Nat := 17870556004450629632
def w71 : Nat := 69806859392385272
def w72 : Nat := 4539697694678990592
def w73 : Nat := 18442521884633399280
def w74 : Nat := 17908837185407744136
def w75 : Nat := 8606510212828919664
def w76 : Nat := 9869789184413698296
def w77 : Nat := 16493559407081481444
def w78 : Nat := 922126094231669964
def w79 : Nat := 17213020425657839328
def w80 : Nat := 17153909778591706638
def w81 : Nat := 15924971278159633664
def w82 : Nat := 17159539364026576418
def w83 : Nat := 17447774138291909154
def w84 : Nat := 15983518966682279376
def w85 : Nat := 14754017507706719424
def w86 : Nat := 2518113565017252594
def w87 : Nat := 3396328892856938274
def w88 : Nat := 13892690936171643084
def w89 : Nat := 17601461820663854148
def w90 : Nat := 13524516048731159472
def w91 : Nat := 4968672104816067828
def w92 : Nat := 5711777382218878788
def w93 : Nat := 6845575888801652480
def w94 : Nat := 17050888365133589664
def w95 : Nat := 6866968313454157644
def w96 : Nat := 11595820078744772844
def w97 : Nat := 12943542831852598176
def w98 : Nat := 11574427654092267680
def w99 : Nat := 17577817561837401072
def w100 : Nat := 18158790778715962368
def w101 : Nat := 18431262713763659720
def w102 : Nat := 3963228146148325120
def w103 : Nat := 18070969245931993800
def w104 : Nat := 18028747355170470450
def w105 : Nat := 14482108531202509050
def w106 : Nat := 14846905667382070794
def w107 : Nat := 17709549861013353924
def w108 : Nat := 778571665642490574
def w109 : Nat := 4254277713131092746
def w110 : Nat := 12610271374108307200
def w111 : Nat := 15875430926332779600
def w112 : Nat := 18226345803934399728
def w113 : Nat := 12649678472152395660
def w114 : Nat := 1084258154755919628
def w115 : Nat := 5826620925090222300
def w116 : Nat := 8309268101867795280
def w117 : Nat := 6868094230541131600
def w118 : Nat := 4957412933946328268
def w119 : Nat := 18082228416801733360
def w120 : Nat := 16915778314696714944
def w121 : Nat := 6123863036051346684
def w122 : Nat := 12541590431802895884
def w123 : Nat := 13416428008381659696
def w124 : Nat := 4551519824092217130
def w125 : Nat := 18206079296368868520
def w126 : Nat := 17555862178641408930
def w127 : Nat := 14954993707731570570
def w128 : Nat := 18228597638108347640
def w129 : Nat := 3490342969619263600
def w130 : Nat := 13891565019084669128
def w131 : Nat := 3472891254771167282
def w132 : Nat := 13901135314323947754
def w133 : Nat := 18182435037542415444
def w134 : Nat := 913681716079365294
def w135 : Nat := 3511172435728281786
def w136 : Nat := 47851476196393130
def w137 : Nat := 9857404096456984780
def w138 : Nat := 17721934948970067440
def w139 : Nat := 15402545749803718080
def w140 : Nat := 12176793295623334140
def w141 : Nat := 6704836252929907980
def w142 : Nat := 8444378152304670000
def w143 : Nat := 3742548397101429744
def w144 : Nat := 1138302174930669516
def w145 : Nat := 8102099357864587376
def w146 : Nat := 8574984534393648896
def w147 : Nat := 17651002172490708212
def w148 : Nat := 13474975696904305408
def w149 : Nat := 3617008641903833650
def w150 : Nat := 18014673391583296000
def w151 : Nat := 17654379923751630080
def w152 : Nat := 12249977906276641280
def w153 : Nat := 14719114078010526788
def w154 : Nat := 17316604797659443280
def w155 : Nat := 3038287259199220266
def w156 : Nat := 6076574518398440532
def w157 : Nat := 12587190073825341102
def w158 : Nat := 11719107999768421026
def w159 : Nat := 864704322795998208
def w160 : Nat := 18378344610675883788
def w161 : Nat := 17510262536618963712
def w162 : Nat := 2497847057451721386
def w163 : Nat := 3526372316402430192
def w164 : Nat := 12658122850304700330
def w165 : Nat := 11577242446809702570
def w166 : Nat := 14973571339666640844
def w167 : Nat := 17678251712765609028
def w168 : Nat := 18446462603027742720
def w169 : Nat := 768438411859724970
def w170 : Nat := 18293002442253389004
def w171 : Nat := 3689294865657692706
def w172 : Nat := 16448522723602523204
def w173 : Nat := 18374697479066094080
def w174 : Nat := 17188138099558353032
def w175 : Nat := 11574992811659010722
def w176 : Nat := 18413117198488340616
def w177 : Nat := 17294094152501360384
def w178 : Nat := 18446687779573189836
def w179 : Nat := 1152654100211371212
def w180 : Nat := 2305575605086653644
def w181 : Nat := 14700029562624999168
def w182 : Nat := 3689292520605548544
def w183 : Nat := 14911082941339586286
def w184 : Nat := 18446474328288463530
def w185 : Nat := 17678035916428738560
def w186 : Nat := 1297016901775388160
def w187 : Nat := 18374686483949813760
def w188 : Nat := 5639718688652545604
def w189 : Nat := 11529411861334242048
def w190 : Nat := 71776995251257548
def w191 : Nat := 6872295447291972684
def w192 : Nat := 12288259087233755784
def w193 : Nat := 57683455203143372
def w194 : Nat := 11529390970613309440
def w195 : Nat := 3746750799263244800
def w196 : Nat := 3689329904000901632
def w197 : Nat := 6917331993331977420
def w198 : Nat := 17726103042933114060
def w199 : Nat := 11529393169636565504
def w200 : Nat := 12321717518132545740
def w201 : Nat := 17294089754454848256
def w202 : Nat := 17654382122774886144
def w203 : Nat := 723437599947631274
def w204 : Nat := 17197782431443897344
def w205 : Nat := 17366147348509553408
def w206 : Nat := 6125026336533673728
def w207 : Nat := 6148895926524396612
def w208 : Nat := 11529393315665453602
def w209 : Nat := 18374912983345188352
def w210 : Nat := 17341885155558211754
def w211 : Nat := 18374910784321932288
def w212 : Nat := 17294033679361818624
def w213 : Nat := 18422762260518325418
def w214 : Nat := 1138354951488815052
def w215 : Nat := 57477846528701388
def w216 : Nat := 14142644529479861316
def w217 : Nat := 18446612720724707464
def w218 : Nat := 16141147358858633216
def w219 : Nat := 17149707385019826176
def w220 : Nat := 18446724286795214336
def w221 : Nat := 261683767471616
def w222 : Nat := 1296755218007916544
def w223 : Nat := 8608424273594762308
def w224 : Nat := 17361588498421825728
def w225 : Nat := 12731817436784918656
def w226 : Nat := 13527556026583976072
def w227 : Nat := 280375465148160
def w228 : Nat := 17329992657400791168
def w229 : Nat := 1083124541087549448
def w230 : Nat := 12297791853048793224
def w231 : Nat := 67253750442421998
def w232 : Nat := 9838301035402668714
def w233 : Nat := 18374705175647490304
def w234 : Nat := 262705969688302
def w235 : Nat := 48038393173158570
def w236 : Nat := 17207128280282169344
def w237 : Nat := 262559940800204
def w238 : Nat := 18446499986423095808
def w239 : Nat := 15996504405167767552
def w240 : Nat := 18374723867345166848
def w241 : Nat := 18393901841219077188
def w242 : Nat := 720586935663331840
def w243 : Nat := 17216923606038006988
def w244 : Nat := 14757432788391882478
def w245 : Nat := 3675217672255110912
def w246 : Nat := 6845554998080719872
def w247 : Nat := 11601132781492469964
def w248 : Nat := 5642531273756789836
def w249 : Nat := 18432351247455280588
def w250 : Nat := 6866947422733225036
def w251 : Nat := 18432332555757604044
def w252 : Nat := 17207390840222969548
def w253 : Nat := 16195191379033383104
def w254 : Nat := 18446538245991777484
def w255 : Nat := 18446649520004508160
def w256 : Nat := 17063189014033244160
def w257 : Nat := 15996729581713214668
def w258 : Nat := 3746713415867891712
def w259 : Nat := 6196747256691901644
def w260 : Nat := 1085099281151364108
def w261 : Nat := 18422724877122972330
def w262 : Nat := 13489312229022214656
def w263 : Nat := 18374873400926579200
def w264 : Nat := 57646071807790284
def w265 : Nat := 11596910605301219520
def w266 : Nat := 724806912831326220
def w267 : Nat := 1075811431551470796
def w268 : Nat := 6149008514797120170
def w269 : Nat := 15987196961927065326
def w270 : Nat := 1229801702959424034
def w271 : Nat := 16186148170770726912
def w272 : Nat := 1011634260673170432
def w273 : Nat := 57459300859912942
def w274 : Nat := 14700010870927322624
def w275 : Nat := 14757245141270676548
def w276 : Nat := 3472487244377407680
def w277 : Nat := 3689517697150995660
def w278 : Nat := 2459678464767330440
def w279 : Nat := 9838150917705703970
def w280 : Nat := 14910867145002715818
def w281 : Nat := 768436066807580808
def w282 : Nat := 12249996597974317824
def w283 : Nat := 17678304489323754564
def w284 : Nat := 47888859591746218
def w285 : Nat := 18446690124625333998
def w286 : Nat := 18422762114489437320
def w287 : Nat := 18398836449405684804
def w288 : Nat := 18389266008137518080
def w289 : Nat := 3684544975424594466
def w290 : Nat := 18422799643913678506
def w291 : Nat := 768473596231821994
def w292 : Nat := 18374742559042843392
def w293 : Nat := 768654208196595438
def w294 : Nat := 4304045595145472682
def w295 : Nat := 14844090874664635904
def w296 : Nat := 227521597591278
def w297 : Nat := 18446678399364613188
def w298 : Nat := 12288221703838402696
def w299 : Nat := 14767002937602273006
def w300 : Nat := 6144110851919201348
def w301 : Nat := 17348077699536568512
def w302 : Nat := 8575134067975061248
def w303 : Nat := 8608349214746279936
def w304 : Nat := 18374836017531226112
def w305 : Nat := 7378697629483820646
def w306 : Nat := 17216698429492559872
def w307 : Nat := 2449995581255328256
def w308 : Nat := 18446500132451983906
def w309 : Nat := 18374929476019608832
def w310 : Nat := 18384294162584445474
def w311 : Nat := 9607678634631714
def w312 : Nat := 18446537661876225092
def w313 : Nat := 18374761250740519936
def w314 : Nat := 12297641735351828480
def w315 : Nat := 187647121205930
def w316 : Nat := 14757170082422194176
def w317 : Nat := 225176545447116
def w318 : Nat := 6125175870115086080
def w319 : Nat := 18374779942438196480
def w320 : Nat := 18446686903399861248
def w321 : Nat := 18446518678120772352
def w322 : Nat := 56075093029632
def w323 : Nat := 17072196900484849824
def w324 : Nat := 14757451334060670924
def w325 : Nat := 17207353456827616460
def w326 : Nat := 14757432642362994380
def w327 : Nat := 6196671613727866880
def w328 : Nat := 17207315197258934784
def w329 : Nat := 12249940522881288192
def w330 : Nat := 12250053549240676044
def w331 : Nat := 3689311212303225088
def w332 : Nat := 17221708680643202252
def w333 : Nat := 8589302374813881600
def w334 : Nat := 16204163393918124224
def w335 : Nat := 17149931685391944704
def w336 : Nat := 1225035174023017216
def w337 : Nat := 12297866911897275596
def w338 : Nat := 3674974680185315840
def w339 : Nat := 14757357729543400106
def w340 : Nat := 3689330050029789730
def w341 : Nat := 1152651755159227050
def w342 : Nat := 18446650250148948650
def w343 : Nat := 18432369939152957132
def w344 : Nat := 17293998494989721600
def w345 : Nat := 3674955988487639296
def w346 : Nat := 3675142905464404736
def w347 : Nat := 57571305017084108
def w348 : Nat := 14700011601071763114
def w349 : Nat := 3675143635608845226
def w350 : Nat := 15987159432502824140
def w351 : Nat := 2450014272953004800
def w352 : Nat := 17678299799219466240
def w353 : Nat := 2497996591033133738
def w354 : Nat := 17361587673788104704
def w355 : Nat := 18446481294725419264
def w356 : Nat := 9847871184613059242
def w357 : Nat := 12297791999077681322
def w358 : Nat := 18216198479838769152
def w359 : Nat := 11574392332281217152
def w360 : Nat := 12297679264776069666
def w361 : Nat := 8574947150998295808
def w362 : Nat := 12259398667934507554
def w363 : Nat := 17216923752066895086
def w364 : Nat := 9799982325021313024
def w365 : Nat := 9838113388281462784
def w366 : Nat := 150117696964744
def w367 : Nat := 2459528347070365696
def w368 : Nat := 37529424241186
def w369 : Nat := 15986934255957377024
def w370 : Nat := 13527405908887011328
def w371 : Nat := 12249790989299875840
def w372 : Nat := 186916976765440
def w373 : Nat := 18446556061516125440
def w374 : Nat := 12321567108377804800
def w375 : Nat := 4919281870686178508
def w376 : Nat := 14757320200119158920
def w377 : Nat := 6148820867675914240
def w378 : Nat := 9838338564826909900
def w379 : Nat := 12250071364765024000
def w380 : Nat := 14699749187159851008
def w381 : Nat := 224300372118528
def w382 : Nat := 9847833801217706154
def w383 : Nat := 3674937296789962752
def w384 : Nat := 14771525306237779968
def w385 : Nat := 2459715994191571626
def w386 : Nat := 3472540227093983472
def w387 : Nat := 13527593556008217258
def w388 : Nat := 12297642465496268970
def w389 : Nat := 14757170958595522764
def w390 : Nat := 18446744069414584320

def s0_T : Nat := 6221254864074593878
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,2,4],[0,3,5])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,16]
def s0_QM : List Nat := [1,8,32]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w0,w2,w1],[w0,w1],[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 8970181431921507452
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,64]
def s1_QM : List Nat := [1,2,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,2,3,1]]
def s1_d_1 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w6,w2,w4],[w7,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [12321]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 15625477333024561368
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [2,4,32]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 3 3 8 73 511 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 13599952493558414524
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[1],[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,16,32,128]
def s3_QM : List Nat := [1,2,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 7 5 3 8 4681 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,2,3,1]]
def s3_d_1 : List (List Nat) := [[w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 1 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w6,w2,w4],[w7,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 1) (nx := s3_x_1) (decHints s3_P 1 [0]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12321]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3847821644733494630
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(17361641481138401520,4,[1,0,3],false),(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[2,1,3],false),(18374966859414961920,3,[2,1,0],true),(3689348814741910323,4,[2,0,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_4
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,1,2)]),(2,[(3,0,2)]),(0,[(1,1,2)]),(2,[(0,0,2)]),(3,[]),(0,[(3,1,2)]),(2,[]),(1,[(1,1,2)]),(4,[(0,0,2)]),(4,[]),(4,[(3,0,2)])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,5,6,8,10,12,13],[0,3,4,7,9,11,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,32,64,256,1024,4096,8192]
def s4_QM : List Nat := [1,8,16,128,512,2048,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 13 13 255 8 8 256 72340172838076673 18446744073709551615 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,6,1,8,11,10,3,2,4,7,9,5,16,13,14,17],[18,19,15,21,23,24,25,26,27,29,31,32,33,12,20,22],[28,30]]
def s4_d_3 : List (List Nat) := [[w9,w0,w2,w10],[w0,w2,w11,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := rfl
def s4_d_4_0 : List (List Nat) := [[w0,w2,w12,w13,w10],[w14,w0,w2,w13,w10],[w0,w2,w15,w4,w10],[w16,w0,w2,w4,w10],[w0,w2,w13,w17,w10],[w18,w0,w2,w13,w10],[w19,w0,w2,w4,w20],[w21,w0,w2,w4,w10],[w18,w0,w2,w20],[w0,w2,w22,w4,w10],[w23,w0,w2,w4,w24],[w19,w23,w0,w2,w4],[w23,w0,w2,w17,w10],[w18,w23,w0,w2,w10],[w18,w23,w0,w2],[w25,w0,w2,w4,w10],[w0,w2,w17,w24],[w0,w26,w2,w4,w10],[w19,w0,w2,w17,w10],[w19,w0,w2,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4_0 : LevelN true s4_T 4 s4_d_4_0 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 46 [16746418622164894240,1843821769556844721,8574942826676771489,87]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4_1 : List (List Nat) := [[w18,w19,w0,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4_1 : LevelN true s4_T 4 s4_d_4_1 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 1 [5]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_d_4 : List (List Nat) := (s4_d_4_0 ++ s4_d_4_1)
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := (LevelN_append s4_l_4_0 s4_l_4_1)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 21 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w0,w2,w13,w4,w10],[w0,w2,w4,w10,w20],[w23,w0,w2,w4,w10],[w0,w2,w4,w10,w24],[w19,w0,w2,w4,w10],[w0,w2,w17,w10],[w18,w0,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 21) (nx := s4_x_4) (decHints s4_P 159 [265749946953843507,2177590797968440096,12790526149585998129,5495257067472036136,13381093013799838747,14056749413976087482,2386540158695787077,1376813082760716321,8377058930454560804,16307732921698422011,6823324944685535411,1597763800921017595,493761481978251]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
theorem s4_n_5 : 7 = s4_d_5.length := rfl
def s4_d_6 : List (List Nat) := [[w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 7) (nx := s4_x_5) (decHints s4_P 26 [5166538284267221683,12691243963128693312,6]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 3761688987579986996
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32]
def s5_QM : List Nat := [1,2,8,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1 : List (List Nat) := [[w2,w27],[w28,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w6,w2,w4],[w7,w2,w4],[w2,w4,w29],[w30,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [12816]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 2112220455163141456
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (18374966859414961920,3,[1,2,0],true) := mkSlice (w := 8) s6_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(18374966859414961920,3,[1,2,0],true),(14757395258967641292,4,[0,2,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[4,6,8,11,12],[0,2,3,5,7,9,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [16,64,256,2048,4096]
def s6_QM : List Nat := [1,4,8,32,128,512,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 511 5 9 512 68853957121 35184372088831 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[3,2,1,5,4,0,6]]
def s6_d_3 : List (List Nat) := [[w31,w32,w4,w10],[w18,w0,w31,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w0,w31,w4,w10],[w0,w2,w17,w4,w10],[w18,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 9 [13724897876]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 11 [27623159812200928]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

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
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 3 4 2 4 85 255 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 6365935209750747224
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,6],[0,1,2,5,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [8,16,64]
def s8_QM : List Nat := [1,2,4,32,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w0,w33],[w34,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w6,w0,w4],[w35,w0,w4],[w0,w4,w1],[w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3991376073322674020
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (71777214294589695,4,[0,2,1],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(17361641481138401520,4,[1,0,3],false),(1085102592571150095,3,[0,1,3],false),(71777214294589695,4,[0,2,1],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(0,[(0,0,2)]),(3,[(0,0,1)]),(3,[(2,1,2)]),(1,[(1,1,2)])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,5,6,8,9,10,12,13],[0,1,3,4,7,11,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,32,64,256,512,1024,4096,8192]
def s9_QM : List Nat := [1,2,8,16,128,2048,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 9 9 255 8 8 256 72340172838076673 18446744073709551615 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[1,0,3,4,9,13,15,16,10,11,14,33,12,17,18,8],[22,34,2,5,6,7,19,20,21,23,24,25,26,27,28,29],[30,31,32,35,36,37,38,39,40,41]]
def s9_d_3 : List (List Nat) := [[w7,w2,w12,w10],[w21,w7,w4,w10],[w7,w2,w36,w10],[w0,w2,w4,w37],[w0,w38,w4,w24],[w0,w2,w36,w24],[w0,w2,w39,w24],[w40,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
theorem s9_n_3 : 8 = s9_d_3.length := rfl
def s9_d_4_0 : List (List Nat) := [[w7,w2,w13,w4,w10],[w0,w2,w12,w13,w10],[w0,w2,w12,w10],[w14,w0,w2,w13,w10],[w0,w2,w4,w10,w41],[w42,w0,w2,w4,w10],[w0,w2,w4,w10,w43],[w44,w0,w2,w4,w10],[w7,w45,w2,w4,w10],[w7,w2,w4,w10,w20],[w0,w2,w46,w4,w10],[w5,w0,w2,w4,w10],[w0,w2,w4,w10,w47],[w0,w2,w4,w20,w24],[w0,w38,w2,w4,w10],[w21,w0,w2,w4,w10],[w0,w2,w36,w10,w20],[w0,w2,w36,w10],[w48,w0,w2,w10,w20],[w0,w2,w49,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_0 : LevelN true s9_T 4 s9_d_4_0 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 35 [10966300286221222977,11002438274023365392,506051106]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4_1 : List (List Nat) := [[w0,w2,w4,w10,w50],[w0,w51,w2,w4,w10],[w0,w2,w4,w10,w52],[w25,w0,w2,w4,w10],[w53,w0,w2,w4,w24],[w54,w0,w2,w4,w24],[w0,w55,w2,w4,w10],[w53,w0,w2,w56,w10],[w53,w0,w2,w39,w10],[w0,w2,w39,w10],[w0,w57,w2,w4,w10],[w0,w2,w58,w4,w10],[w0,w59,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4_1 : LevelN true s9_T 4 s9_d_4_1 := levelStep_fast (nl := 8) (nx := s9_x_3) (decHints s9_P 13 [969405894885730]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_d_4 : List (List Nat) := (s9_d_4_0 ++ s9_d_4_1)
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := (LevelN_append s9_l_4_0 s9_l_4_1)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 33 = s9_d_4.length := rfl
def s9_d_5 : List (List Nat) := [[w0,w2,w13,w4,w10],[w7,w0,w2,w4,w10],[w45,w0,w2,w4,w10],[w0,w2,w4,w10,w20],[w0,w60,w2,w4,w10],[w61,w0,w2,w4,w10],[w0,w2,w4,w10,w24],[w53,w0,w2,w4,w10],[w54,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 33) (nx := s9_x_4) (decHints s9_P 186 [7609892064018705,8516869987334595890,13484060112961213459,1158182886171548850,3544862094947123713,13889722198783865691,153469906290737665,1297599656137785856,2450845241213719132,12914003011045433344,10092763586149162544,13529565346738090775,3297218544893211440,904555044668396]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 9 = s9_d_5.length := rfl
def s9_d_6 : List (List Nat) := [[w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 9) (nx := s9_x_5) (decHints s9_P 24 [23381877406662977,11546097210]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 8680820740569200760
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[],[0]],[3,5,6],[1,2,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide +kernel)
def s10_PM : List Nat := [8,32,64]
def s10_QM : List Nat := [2,4,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,3,1,2,5]]
def s10_d_1 : List (List Nat) := [[w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 1 = s10_d_1.length := rfl
def s10_d_2 : List (List Nat) := [[w6,w0,w4],[w6,w4],[w35,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 1) (nx := s10_x_1) (decHints s10_P 1 [0]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 3 = s10_d_2.length := rfl
def s10_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 3) (nx := s10_x_2) (decHints s10_P 5 [274960]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 16782920098433788136
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,5,6],[1,2,4])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64]
def s11_QM : List Nat := [2,4,16]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 3 3 8 73 511 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := []
def s11_d_3 : List (List Nat) := [[w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 1718149474722256856
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,4,[3,0,2],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (17361641481138401520,3,[1,3,0],true) := mkSlice (w := 4) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (12297829382473034410,4,[2,3,1],false) := mkSlice (w := 1) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],true) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,4,[3,0,2],false),(1085102592571150095,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(3689348814741910323,3,[0,2,3],false),(17361641481138401520,3,[1,3,0],true),(12297829382473034410,4,[2,3,1],false),(71777214294589695,3,[0,1,2],false),(18374966859414961920,4,[0,1,2],true)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_7
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(1,[(0,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(3,1,2)]),(0,[]),(2,[(3,0,1),(3,3,2)]),(1,[]),(1,[(2,0,1)]),(5,[(3,0,1)]),(2,[(0,0,2)]),(5,[(2,0,2),(3,3,1)]),(6,[]),(7,[]),(2,[(3,0,1)]),(2,[(3,0,2)]),(5,[(0,0,1)]),(0,[(2,1,2)]),(5,[(2,0,2)]),(1,[(3,0,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,7,8,9,10,12],[0,1,2,5,11,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,128,256,512,1024,4096]
def s12_QM : List Nat := [1,2,4,32,2048,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 22 22 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[9,5,2,7,3,15,14,4,0,1,10,11,6,22,30,31],[23,24,27,26,12,29,25,28,32,18,8,33,34,35,36,37],[17,44,45,53,54,55,81,87,16,38,39,40,41,42,43,50],[52,56,58,59,62,64,19,71,72,78,79,80,90,96,97,98],[101,106,109,110,116,127,13,46,47,48,49,51,57,60,61,63],[65,66,69,70,73,74,77,82,83,84,85,86,88,89,21,92],[93,94,95,99,100,103,105,108,111,114,115,117,119,120,121,124],[125,132,133,134,139,140,142,67,68,75,76,20,91,102,104,107],[112,113,118,122,123,126,128,129,130,131,135,136,137,138,141,144],[147,143,145,146,148,149,150,151,152,153,154]]
def s12_d_2 : List (List Nat) := [[w18,w31,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [8]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 1 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w31,w62,w4,w10],[w18,w2,w62,w10],[w18,w45,w6,w31],[w6,w63,w64,w4],[w65,w0,w31,w4],[w18,w35,w31,w29],[w66,w2,w63,w29],[w18,w67,w0,w2],[w0,w38,w63,w4],[w0,w2,w63,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 1) (nx := s12_x_2) (decHints s12_P 8 [47840452379321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 10 = s12_d_3.length := rfl
def s12_d_4_0 : List (List Nat) := [[w45,w2,w27,w10],[w61,w0,w27,w10],[w0,w2,w17,w27,w10],[w54,w0,w2,w27,w10],[w0,w69,w27,w10],[w0,w2,w70,w27,w10],[w71,w0,w2,w27,w10],[w2,w62,w4,w10],[w45,w6,w31,w4,w10],[w19,w45,w6,w4,w10],[w18,w45,w6,w2,w10],[w72,w6,w0,w4,w10],[w6,w0,w63,w4,w10],[w6,w0,w63,w4],[w6,w0,w31,w4,w73],[w18,w6,w0,w31,w4],[w0,w2,w4,w74,w10],[w75,w0,w2,w4,w10],[w76,w0,w2,w4,w10],[w65,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_0 : LevelN true s12_T 4 s12_d_4_0 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 63 [4942850418970010248,10531715138754544791,7735807061968104283,11095637735585297297,39127229802428601]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_1 : List (List Nat) := [[w2,w77,w4,w10],[w54,w14,w0,w2,w10],[w0,w2,w15,w4,w73],[w78,w0,w13,w4,w10],[w9,w0,w2,w4,w10],[w0,w2,w79,w4,w10],[w0,w2,w80,w4,w10],[w0,w2,w11,w4,w10],[w0,w2,w17,w33,w10],[w0,w2,w81,w4,w73],[w35,w69,w4,w10],[w35,w31,w4,w29,w10],[w35,w2,w17,w29,w10],[w18,w35,w2,w29,w10],[w35,w72,w0,w4,w10],[w0,w31,w82,w4,w10],[w35,w0,w31,w4,w73],[w18,w35,w0,w31,w4],[w0,w2,w4,w83,w10],[w0,w2,w84,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_1 : LevelN true s12_T 4 s12_d_4_1 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 21 [9906690700542546106,1628656327554]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_2 : List (List Nat) := [[w35,w0,w85,w4,w10],[w86,w0,w2,w4,w10],[w35,w0,w59,w4,w10],[w87,w0,w2,w4,w10],[w35,w0,w88,w4,w10],[w0,w2,w4,w89,w10],[w0,w90,w2,w4,w10],[w91,w0,w2,w4,w10],[w92,w0,w2,w4,w10],[w8,w0,w4,w10,w24],[w53,w93,w0,w2,w4],[w0,w2,w94,w4,w10],[w95,w0,w2,w4,w10],[w96,w0,w2,w4,w10],[w0,w97,w2,w4,w10],[w98,w0,w2,w99,w10],[w0,w2,w29,w100,w10],[w0,w2,w63,w29,w10],[w0,w2,w63,w29],[w61,w0,w69,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_2 : LevelN true s12_T 4 s12_d_4_2 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 19 [14677497168548862875,1205632192155392]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_3 : List (List Nat) := [[w0,w69,w4,w10,w24],[w19,w0,w69,w4,w10],[w0,w69,w4,w10,w101],[w102,w0,w69,w4,w10],[w67,w0,w2,w4,w10],[w18,w0,w31,w2,w29],[w0,w2,w4,w103,w10],[w0,w2,w4,w104,w10],[w53,w18,w0,w2,w29],[w0,w105,w2,w4,w10],[w0,w2,w106,w4,w10],[w0,w2,w4,w107,w10],[w108,w0,w2,w4,w10],[w109,w0,w2,w4,w10],[w19,w5,w0,w4,w10],[w53,w0,w110,w2,w4],[w45,w0,w2,w100,w10],[w0,w2,w111,w4,w10],[w45,w0,w2,w112,w10],[w18,w45,w0,w31,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_3 : LevelN true s12_T 4 s12_d_4_3 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 12 [7710751976182188721]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_4 : List (List Nat) := [[w0,w113,w2,w4,w10],[w114,w45,w0,w2,w10],[w115,w0,w2,w4,w10],[w45,w0,w2,w56,w10],[w53,w18,w45,w0,w2],[w116,w0,w2,w4,w10],[w18,w117,w0,w2,w10],[w118,w0,w4,w1,w10],[w61,w0,w2,w119,w10],[w0,w2,w120,w4,w10],[w121,w0,w2,w4,w10],[w0,w122,w2,w4,w10],[w0,w123,w2,w4,w10],[w124,w0,w2,w4,w10],[w0,w38,w4,w1,w10],[w0,w2,w4,w125,w10],[w0,w2,w4,w126,w10],[w0,w2,w63,w4,w20],[w0,w2,w127,w4,w10],[w61,w0,w38,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_4 : LevelN true s12_T 4 s12_d_4_4 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 20 [12759288942295015936,62193971]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_5 : List (List Nat) := [[w0,w38,w4,w128,w10],[w129,w0,w38,w4,w10],[w0,w60,w2,w68,w10],[w61,w0,w2,w68,w10],[w0,w130,w2,w68,w10],[w131,w0,w2,w68,w10],[w0,w132,w2,w4,w10],[w0,w2,w4,w133,w10],[w134,w0,w2,w4,w10],[w135,w0,w2,w4,w10],[w136,w0,w2,w63,w4],[w61,w137,w0,w4,w10],[w0,w60,w2,w138,w10],[w0,w2,w139,w4,w10],[w140,w0,w2,w4,w10],[w141,w0,w2,w4,w10],[w142,w0,w2,w4,w10],[w0,w2,w63,w64,w4],[w66,w0,w2,w63,w4],[w143,w0,w31,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_5 : LevelN true s12_T 4 s12_d_4_5 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 34 [5911901751601746331,2312040613199028299,14698346976700857264]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4_6 : List (List Nat) := [[w18,w144,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4_6 : LevelN true s12_T 4 s12_d_4_6 := levelStep_fast (nl := 10) (nx := s12_x_3) (decHints s12_P 0 []) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_d_4 : List (List Nat) := ((s12_d_4_0 ++ (s12_d_4_1 ++ s12_d_4_2)) ++ ((s12_d_4_3 ++ s12_d_4_4) ++ (s12_d_4_5 ++ s12_d_4_6)))
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := (LevelN_append (LevelN_append s12_l_4_0 (LevelN_append s12_l_4_1 s12_l_4_2)) (LevelN_append (LevelN_append s12_l_4_3 s12_l_4_4) (LevelN_append s12_l_4_5 s12_l_4_6)))
def s12_x_4 := toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4 : 121 = s12_d_4.length := by decide +kernel
def s12_d_5_0 : List (List Nat) := [[w0,w2,w4,w27,w10],[w0,w2,w27,w10],[w145,w0,w2,w10],[w146,w0,w2,w4,w10],[w45,w6,w2,w4,w10],[w6,w0,w60,w4,w10],[w61,w6,w0,w4,w10],[w6,w0,w31,w4,w10],[w19,w6,w0,w4,w10],[w6,w0,w2,w17,w4,w10],[w6,w0,w2,w4,w10,w73],[w54,w6,w0,w2,w4,w10],[w18,w6,w0,w2,w4,w10],[w30,w2,w13,w4,w10],[w14,w0,w2,w4,w10],[w0,w2,w15,w4,w10],[w0,w2,w13,w17,w4,w10],[w0,w2,w13,w4,w10,w73],[w54,w0,w2,w13,w4,w10],[w18,w0,w2,w13,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_0 : LevelN true s12_T 5 s12_d_5_0 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 314 [10705091645243215400,12837793318504732744,13106180966754794358,9548857734719610402,4734512642226173819,16286828330162917915,2382985926582342721,10715112005688238777,4905626438729807067,4697603794257791377,10788896494684222260,4905567967185067161,5279267359163499604,3694239297121338307,12695295829508185180,4328799428244883718,7048709235349180468,15070210718935822866,1162491726829527314,5035373423331005793,2406823327068009026,6252967436304761835,15051293906737372431,5913080435043]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_1 : List (List Nat) := [[w0,w2,w4,w33,w10],[w0,w2,w81,w4,w10],[w35,w2,w4,w29,w10],[w35,w0,w60,w4,w10],[w35,w0,w31,w4,w10],[w35,w0,w2,w17,w4,w10],[w35,w0,w2,w4,w10,w73],[w54,w35,w0,w2,w4,w10],[w18,w35,w0,w2,w4,w10],[w0,w2,w4,w147,w10],[w0,w148,w2,w4,w10],[w7,w98,w2,w4,w10],[w7,w0,w2,w17,w4,w10],[w7,w0,w2,w4,w10,w73],[w54,w7,w0,w2,w4,w10],[w18,w7,w0,w2,w4,w10],[w8,w0,w2,w4,w10],[w93,w0,w2,w4,w10],[w98,w0,w31,w2,w4,w10],[w98,w0,w2,w4,w10,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_1 : LevelN true s12_T 5 s12_d_5_1 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 264 [3531279724712165922,2455044973321835041,6926292162966656020,1449748597406040593,3768045869694980445,5105449933253252010,4227112864656203572,2379255348126603219,9021257962633902748,17486687981109445533,10208645537724573265,4904719160171396049,3685599695424520706,8219863254337349378,1458796964677227057,2238578319524970261,6070291620328247656,3693533494153060964,2233800628520500740,11668880292511634441,18]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_2 : List (List Nat) := [[w53,w98,w0,w2,w4,w10],[w19,w98,w0,w2,w4,w10],[w0,w2,w29,w1,w10],[w61,w0,w2,w29,w10],[w0,w69,w2,w4,w10],[w0,w69,w4,w10],[w149,w0,w4,w10],[w0,w31,w2,w4,w29,w10],[w0,w2,w4,w29,w10,w24],[w53,w0,w2,w4,w29,w10],[w19,w0,w2,w4,w29,w10],[w0,w2,w17,w29,w10],[w18,w0,w2,w29,w10],[w0,w2,w4,w150,w10],[w0,w28,w2,w4,w10],[w0,w2,w4,w151,w10],[w30,w0,w31,w2,w4,w10],[w30,w0,w2,w4,w10,w24],[w53,w30,w0,w2,w4,w10],[w30,w19,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_2 : LevelN true s12_T 5 s12_d_5_2 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 300 [4557376557525820400,2891320331328418320,643243061887387464,1152077081002639872,9564525154648624576,1807584119765401857,8378460299059150865,2169925007265483076,13588639307594797405,3594287542275727860,4645676422485369182,17799283443650014993,4769049498897953042,15129865973798015219,1062480625942515379,2918938437313671403,795730498079957589,1157448242576822220,4684049766357877569,1162547669353238560,2454479536329610241,4823955976913695796,7129852360265507138,53206683856544036]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_3 : List (List Nat) := [[w5,w0,w2,w4,w10],[w0,w110,w2,w4,w10],[w45,w0,w2,w1,w10],[w45,w0,w31,w2,w4,w10],[w45,w0,w2,w4,w10,w24],[w53,w45,w0,w2,w4,w10],[w19,w45,w0,w2,w4,w10],[w18,w45,w0,w2,w10],[w118,w0,w2,w4,w10],[w0,w2,w4,w119,w10],[w152,w0,w60,w2,w4,w10],[w152,w0,w2,w4,w1,w10],[w3,w152,w0,w2,w4,w10],[w61,w152,w0,w2,w4,w10],[w0,w60,w2,w4,w10,w20],[w0,w2,w4,w1,w10,w20],[w3,w0,w2,w4,w10,w20],[w61,w0,w2,w4,w10,w20],[w0,w38,w2,w4,w10],[w0,w38,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_3 : LevelN true s12_T 5 s12_d_5_3 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 233 [1253219152928178657,302660234163519552,16262569172938061374,122739582975482656,17335185880124753967,17339685476049629264,436621517890978868,5413594049423619151,5814147235354643503,2454785119117950384,4931707816643675906,2540953845909955110,3607432981427263074,5701879625049732879,9292705101997421126,10444167833846874640,6000851964052702195,9084661988868555071,3743776568739366000,5282520393308001364,189765]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_4 : List (List Nat) := [[w21,w0,w4,w10],[w48,w0,w2,w4,w10],[w0,w153,w2,w4,w10],[w0,w2,w4,w68,w10],[w0,w2,w68,w10],[w0,w2,w154,w10],[w136,w0,w60,w2,w4,w10],[w136,w0,w2,w4,w1,w10],[w136,w3,w0,w2,w4,w10],[w136,w61,w0,w2,w4,w10],[w137,w0,w2,w4,w10],[w0,w2,w4,w138,w10],[w23,w0,w60,w2,w4,w10],[w23,w0,w2,w4,w1,w10],[w3,w23,w0,w2,w4,w10],[w61,w23,w0,w2,w4,w10],[w2,w49,w4,w10],[w155,w2,w4,w10],[w3,w0,w2,w4,w10],[w72,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_4 : LevelN true s12_T 5 s12_d_5_4 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 242 [76594547867398625,1320980766528717620,2617454776199275026,4847350355407675438,11887781185614402083,16293462573630230391,17306013052120145409,2390372514513686595,6048385216403483983,2608152014325432144,4544149690902639633,17302832405755999352,17379708756304265716,2733692756662751749,36033063866819856,16293462568256161856,13640229121767382529,451837981277364704,882147195209457668,17517]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_5 : List (List Nat) := [[w34,w2,w4,w10],[w156,w2,w4,w10],[w0,w2,w4,w100,w10],[w3,w0,w157,w2,w4,w10],[w3,w158,w0,w2,w4,w10],[w159,w0,w2,w4,w10],[w3,w0,w2,w4,w10,w160],[w3,w0,w2,w4,w161,w10],[w0,w2,w4,w161,w10],[w0,w2,w4,w52],[w0,w2,w63,w4,w10],[w0,w2,w63,w4],[w0,w31,w2,w32,w4,w10],[w162,w0,w31,w2,w4,w10],[w0,w31,w2,w4,w112,w10],[w0,w2,w4,w112,w10],[w163,w0,w31,w2,w4,w10],[w0,w31,w2,w4,w73],[w18,w0,w31,w2,w4],[w114,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_5 : LevelN true s12_T 5 s12_d_5_5 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 224 [4170748292100602850,2598556588989165406,3923768885622358305,4909225564949913923,3463851148115731572,136027623732036656,2026058957335946526,7367629462949667107,7053530059888276532,3458765544724101439,4770459080576065566,4905003366581887006,240713896246379524,3698404174040218724,15331755285109813334,2382974163650411720,16402944390734218032,1361]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5_6 : List (List Nat) := [[w0,w31,w2,w4,w10],[w0,w2,w4,w56,w10],[w53,w18,w0,w2,w4],[w0,w2,w4,w99,w10],[w78,w0,w2,w4,w10],[w18,w0,w2,w4,w10],[w0,w85,w2,w4,w10],[w0,w59,w2,w4,w10],[w18,w0,w164,w2,w4,w10],[w18,w165,w0,w2,w4,w10],[w18,w0,w2,w166,w4,w10],[w18,w0,w88,w2,w4,w10],[w0,w88,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5_6 : LevelN true s12_T 5 s12_d_5_6 := levelStep_fast (nl := 121) (nx := s12_x_4) (decHints s12_P 191 [3761636468988318226,307390546089305412,7328470412706530308,8871916379403793152,461106796354015762,5171895180883726912,379204110269834240,4693067492633873152,4992011505775953053,14729324235330066,387890456678498373,2388685043683181415,8089309652111990593,1604]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_d_5 : List (List Nat) := ((s12_d_5_0 ++ (s12_d_5_1 ++ s12_d_5_2)) ++ ((s12_d_5_3 ++ s12_d_5_4) ++ (s12_d_5_5 ++ s12_d_5_6)))
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := (LevelN_append (LevelN_append s12_l_5_0 (LevelN_append s12_l_5_1 s12_l_5_2)) (LevelN_append (LevelN_append s12_l_5_3 s12_l_5_4) (LevelN_append s12_l_5_5 s12_l_5_6)))
def s12_x_5 := toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5 : 133 = s12_d_5.length := by decide +kernel
def s12_d_6_0 : List (List Nat) := [[w6,w0,w2,w4,w10],[w0,w2,w13,w4,w10],[w35,w0,w2,w4,w10],[w7,w0,w2,w4,w10],[w98,w0,w2,w4,w10],[w0,w2,w4,w29,w10],[w30,w0,w2,w4,w10],[w45,w0,w2,w4,w10],[w152,w0,w2,w4,w10],[w0,w2,w4,w10,w20],[w136,w0,w2,w4,w10],[w23,w0,w2,w4,w10],[w0,w60,w2,w4,w10],[w0,w2,w4,w1,w10],[w3,w0,w2,w4,w10],[w61,w0,w2,w4,w10],[w0,w31,w2,w4,w10],[w0,w2,w4,w10,w24],[w53,w0,w2,w4,w10],[w19,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_0 : LevelN true s12_T 6 s12_d_6_0 := levelStep_fast (nl := 133) (nx := s12_x_5) (decHints s12_P 856 [16310677900515938850,3538617792706276097,4693077027926970658,12948767756625593211,1353579288892329396,88964853424919102,15050975808372937921,153734953300992545,2530479985687417378,3330344931843778241,16073312972593576975,1157724304810585620,1783763970437485841,7902863194156446814,562950159581839647,630821855086773566,2243340034085367297,102489953648376275,553221603704443137,1382073192928974111,1305442287805922623,1289139596294590960,4549237203070357841,1347123992781263135,1302104346338599468,507710557926524784,16195489618596990983,16149372465807622227,2233800941484511250,2463238103826694911,2400172452771668798,1230065517047386146,3414561050835620389,5626541943856452967,1289580853050012175,5930980322912966959,2387368433471783198,12894404019138732862,2387208265267029519,1135739565552771361,1239582117863588087,1225279698859283697,4580441402172096018,5692831431175591264,8949632399344337415,16355999765284986372,233905728161726208,8078949620567518723,3546671783763445677,8138865800633069874,4552632211828051759,3698356085941366834,3458811032948260644,18180842971872687155,4680980571692938452,4845926194661619727,3459327468069390083,8355935556954182880,3386712550486719667,3473084570393346807,4824746649828057118,8210659482182855489,6846691094079414253,4842216634098914800,6430953571366417219,18435519374013211638,4481418291087271170,6859038514573823541,4563313090617423155,3761403256595501131,3755541119242181955,3617621121951814708,3690523079923085617,15284968867725833008,6221691434610916301,101]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6_1 : List (List Nat) := [[w0,w2,w17,w4,w10],[w0,w2,w4,w10,w73],[w54,w0,w2,w4,w10],[w18,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6_1 : LevelN true s12_T 6 s12_d_6_1 := levelStep_fast (nl := 133) (nx := s12_x_5) (decHints s12_P 168 [144396705147645003,3458875933862731550,6858426246349489648,12457237828224438277,8076402279468828528,6139978537455842567,16164931257535627317,11957057216829194259,2163661926734516960,17466434907686175205,15418653191158456757,13835151923401323363,17328197082459460049,6171046426238604834,5498984227935]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_d_6 : List (List Nat) := (s12_d_6_0 ++ s12_d_6_1)
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := (LevelN_append s12_l_6_0 s12_l_6_1)
def s12_x_6 := toC16 s12_d_6
theorem s12_n_6 : 24 = s12_d_6.length := rfl
def s12_d_7 : List (List Nat) := [[w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 24) (nx := s12_x_6) (decHints s12_P 24 [12379123840832985899,5493314144471567163,8965608222158093548]) s12_cfg s12_l_6 s12_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 18194820125499128960
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[7,10,11,12,13,14],[3,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [128,1024,2048,4096,8192,16384]
def s13_QM : List Nat := [8,32,64,256,512]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 6 5 32 34636833 1073741823 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [992]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 1402842989007988292
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,11,15),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[3,1,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (12249977906276641280,3,[2,4,1],true) := mkSlice (w := 9) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (17294086455919964160,4,[4,0,1],false) := mkSlice (w := 12) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (67555025218437360,3,[0,1,4],false) := mkSlice (w := 4) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (1080880403494997760,4,[1,0,4],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (11574427654092267680,4,[1,4,3],false) := mkSlice (w := 5) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (13889313184910721216,3,[3,4,0],true) := mkSlice (w := 6) s14_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (1085102592571150095,7,[0,1,3,4],false) := mkSlice (w := 0) s14_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_11 : SliceProp true s14_R s14_T (5787213827046133840,4,[3,1,4],false) := mkSlice (w := 4) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_12 : SliceProp true s14_R s14_T (17361641481138401520,8,[0,3,1,4],false) := mkSlice (w := 4) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_13 : SliceProp true s14_R s14_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_14 : SliceProp true s14_R s14_T (280375465148160,4,[2,0,1],false) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_15 : SliceProp true s14_R s14_T (18374966859414961920,7,[1,4,2,0],false) := mkSlice (w := 8) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_16 : SliceProp true s14_R s14_T (18446462603027742720,5,[2,0,3,1],true) := mkSlice (w := 16) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_17 : SliceProp true s14_R s14_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_18 : SliceProp true s14_R s14_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_19 : SliceProp true s14_R s14_T (17361376567555522560,4,[0,1,3],true) := mkSlice (w := 20) s14_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_20 : SliceProp true s14_R s14_T (3674993371882992384,4,[2,0,4],false) := mkSlice (w := 8) s14_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_21 : SliceProp true s14_R s14_T (264913582878960,3,[0,3,1],false) := mkSlice (w := 4) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[3,1,4],false),(2459565876494606882,4,[2,3,4],false),(12297829382473034410,6,[1,2,4,3],false),(12249977906276641280,3,[2,4,1],true),(17294086455919964160,4,[4,0,1],false),(67555025218437360,3,[0,1,4],false),(1080880403494997760,4,[1,0,4],false),(361700864190383365,4,[3,1,4],false),(11574427654092267680,4,[1,4,3],false),(13889313184910721216,3,[3,4,0],true),(1085102592571150095,7,[0,1,3,4],false),(5787213827046133840,4,[3,1,4],false),(17361641481138401520,8,[0,3,1,4],false),(16557098929935,4,[0,3,1],false),(280375465148160,4,[2,0,1],false),(18374966859414961920,7,[1,4,2,0],false),(18446462603027742720,5,[2,0,3,1],true),(4222189076152335,3,[0,1,4],false),(3472328296227680304,4,[0,3,4],false),(17361376567555522560,4,[0,1,3],true),(3674993371882992384,4,[2,0,4],false),(264913582878960,3,[0,3,1],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_21
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(2,[(0,1,3)]),(3,[]),(4,[]),(5,[]),(6,[]),(0,[]),(7,[(0,0,1)]),(2,[(3,1,3)]),(8,[]),(9,[]),(10,[]),(7,[(0,0,2)]),(11,[(0,0,2)]),(12,[]),(13,[]),(10,[(1,0,1),(3,4,3)]),(7,[]),(14,[(3,0,1)]),(15,[(3,2,3),(1,0,3)]),(10,[(1,0,1),(0,4,2)]),(10,[(1,0,3),(3,0,1)]),(15,[]),(15,[(3,2,3),(3,0,3)]),(1,[(3,0,1)]),(10,[(1,1,3),(2,4,0)]),(16,[(0,0,1)]),(1,[(3,0,2),(3,3,1)]),(13,[(2,1,2)]),(17,[]),(15,[(0,2,3)]),(15,[(1,0,1),(3,2,3)]),(14,[(0,0,1)]),(18,[]),(16,[(0,0,2)]),(19,[]),(15,[(1,0,1),(0,2,3)]),(20,[]),(14,[]),(15,[(3,2,3)]),(10,[(1,0,3),(0,4,2)]),(18,[(2,0,1)]),(1,[(0,0,2)]),(20,[(0,0,2)]),(11,[]),(10,[(3,1,3),(1,4,0)]),(15,[(0,0,3),(0,2,3)]),(15,[(0,0,3)]),(10,[(3,1,3)]),(16,[]),(1,[]),(18,[(0,0,1)]),(10,[(3,0,1)]),(2,[]),(15,[(3,2,3),(2,0,1)]),(15,[(3,1,3),(1,4,0)]),(10,[(1,0,1)]),(10,[(2,2,3),(1,1,3)]),(15,[(1,0,1),(3,4,3)]),(10,[(3,1,3),(3,4,2)]),(12,[(3,2,3),(0,1,3)]),(20,[(0,0,1)]),(15,[(1,0,3)]),(2,[(0,2,3)]),(2,[(3,2,3)]),(10,[(1,0,1),(2,4,3)]),(15,[(1,0,3),(2,4,1)]),(15,[(3,0,3),(1,4,1)]),(12,[(1,2,3)]),(10,[(0,1,3)]),(10,[(2,1,3)]),(10,[(1,1,3)]),(13,[(0,0,1)]),(12,[(2,0,1),(0,1,3)]),(10,[(3,1,2),(1,4,3)]),(10,[(2,1,3),(3,4,2)]),(1,[(3,0,2)]),(15,[(3,1,3),(0,2,3)]),(10,[(2,2,3),(1,4,1)]),(21,[]),(12,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(3,4,3)]),(15,[(3,1,3)]),(15,[(1,1,3),(2,4,0)]),(15,[(1,0,1),(0,4,3)]),(15,[(1,0,1)]),(10,[(1,0,3),(2,4,1)]),(15,[(1,1,3)]),(10,[(3,0,3),(1,4,1)]),(14,[(0,0,2)]),(20,[(3,0,2)]),(14,[(3,0,2)]),(12,[(2,0,1),(1,4,2)]),(12,[(2,0,1),(0,1,2)]),(12,[(0,0,2),(3,4,1)]),(12,[(0,0,2),(3,4,3)]),(15,[(3,0,3)]),(12,[(0,0,2),(0,1,3)]),(12,[(2,1,3),(0,0,2)]),(10,[(3,1,2)]),(12,[(2,1,2)]),(12,[(0,0,3),(1,4,2)]),(12,[(2,0,3),(1,4,2)]),(12,[(3,2,3)]),(12,[(1,0,2),(0,4,1)]),(10,[(2,2,3)]),(15,[(3,0,3),(0,2,3)]),(12,[(2,0,2),(0,1,3)]),(12,[(2,1,3),(2,0,2)]),(12,[(3,0,2),(0,0,1)]),(12,[(3,0,1)]),(10,[(0,1,2)]),(12,[(0,1,2),(0,0,1)]),(12,[(0,2,3),(0,0,1)]),(12,[(1,2,3),(0,0,1)]),(12,[(2,2,3),(0,0,1)]),(12,[(3,2,3),(0,0,1)]),(12,[(0,1,3),(0,0,1)]),(10,[(3,0,2),(1,4,1)]),(10,[(3,0,2)]),(12,[(3,0,1),(1,2,3)]),(12,[(0,0,3)]),(12,[(0,0,3),(3,4,1)]),(12,[(2,1,2),(0,0,3)]),(12,[(1,0,3),(2,4,2)]),(10,[(1,0,3)]),(12,[(1,0,3),(0,4,1)]),(12,[(2,0,3),(3,4,1)]),(12,[(2,0,3),(2,1,2)]),(12,[(3,0,3),(1,4,2)]),(10,[(3,0,3)]),(12,[(0,1,2),(3,4,0)]),(12,[(0,1,2),(3,4,3)]),(12,[(2,1,2),(0,4,3)]),(12,[(2,1,2),(3,4,3)]),(12,[(0,2,3),(3,4,1)]),(12,[(0,1,3),(1,2,3)]),(12,[(1,2,3),(0,4,1)]),(12,[(2,2,3),(3,4,1)]),(12,[(3,2,3),(3,4,1)]),(12,[(2,1,3),(3,2,3)]),(12,[(0,1,3),(1,4,2)]),(12,[(2,1,3),(1,4,2)]),(12,[(2,0,2)]),(12,[(0,0,2)]),(12,[(1,0,2)]),(12,[(3,0,2)]),(12,[(0,0,1)]),(12,[(2,0,3)]),(12,[(1,0,3)]),(12,[(3,0,3)]),(12,[(0,1,2)]),(12,[(0,2,3)]),(12,[(2,2,3)]),(12,[(0,1,3)]),(12,[(2,1,3)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,6,9,10,13,14,15,16,17,18,20,21,22,24,25,28],[0,1,3,4,5,7,8,11,12,19,23,26,27,29,30,31])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,64,512,1024,8192,16384,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,268435456]
def s14_QM : List Nat := [1,2,8,16,32,128,256,2048,4096,524288,8388608,67108864,134217728,536870912,1073741824,2147483648]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 158 158 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[2,6,19,3,40,35,20,8,39,24,4,52,13,16,17,55],[36,51,43,11,12,33,34,32,5,87,27,37,49,50,7,31],[65,71,21,73,28,25,56,41,64,38,72,98,84,46,9,58],[89,22,57,26,54,10,70,1,14,66,75,42,101,105,61,74],[77,95,102,0,158,159,161,23,175,107,167,170,176,63,127,162],[164,188,190,253,112,165,171,172,174,177,181,182,184,197,219,86],[123,132,160,168,169,178,183,185,186,189,192,193,196,198,199,67],[226,231,233,236,239,271,274,88,305,308,339,103,163,166,191,194],[195,201,203,204,213,215,216,223,227,229,244,247,256,263,264,265],[268,272,284,90,309,318,323,329,104,113,173,179,180,187,200,202],[59,210,69,212,218,222,224,225,232,234,238,80,245,251,254,261],[266,267,275,276,277,278,282,285,288,291,292,300,301,302,303,316],[317,319,330,331,332,335,338,348,47,206,207,208,68,214,220,228],[230,235,237,240,242,246,248,250,252,255,257,258,259,260,270,273],[279,280,281,283,289,290,294,297,306,307,311,321,322,327,328,337],[340,341,342,154,44,48,205,209,211,217,221,241,243,249,82,262],[269,286,287,293,296,304,310,312,313,92,93]]
def s14_d_3 : List (List Nat) := [[w2,w15,w167,w168],[w169,w15,w170,w168],[w171,w172,w10,w168],[w2,w172,w173,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4_0 : List (List Nat) := [[w2,w15,w174,w4,w168],[w175,w2,w10,w176,w168],[w0,w2,w177,w176,w168],[w169,w2,w15,w168,w178],[w179,w0,w2,w15,w168],[w180,w0,w2,w15,w168],[w2,w13,w167,w10,w168],[w169,w181,w2,w13,w168],[w9,w0,w181,w2,w168],[w169,w182,w2,w15,w168],[w169,w2,w183,w15,w168],[w169,w2,w15,w168,w184],[w169,w2,w15,w185,w168],[w186,w0,w2,w4,w168],[w169,w171,w13,w10,w168],[w169,w2,w13,w173,w168],[w169,w13,w170,w10,w168],[w35,w2,w167,w10,w168],[w169,w35,w181,w2,w168],[w152,w2,w172,w187,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_0 : LevelN true s14_T 4 s14_d_4_0 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 14 [18220676854329702415,4183757154543079312,10]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_1 : List (List Nat) := [[w188,w152,w2,w187,w168],[w189,w0,w2,w187,w178],[w190,w189,w0,w2,w168],[w191,w192,w2,w10,w168],[w193,w194,w0,w2,w168],[w195,w194,w0,w2,w168],[w196,w194,w0,w2,w187],[w197,w152,w0,w2,w187],[w152,w0,w2,w198,w187],[w199,w0,w2,w187,w178],[w0,w200,w2,w201,w168],[w0,w200,w2,w202,w168],[w203,w2,w204,w10,w168],[w0,w2,w204,w205,w168],[w179,w206,w0,w2,w168],[w207,w208,w2,w10,w168],[w169,w0,w2,w173,w178],[w169,w0,w2,w209,w168],[w152,w2,w167,w10,w168],[w23,w2,w167,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_1 : LevelN true s14_T 4 s14_d_4_1 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 1 [10]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4_2 : List (List Nat) := [[w0,w2,w210,w211,w168],[w0,w2,w212,w213,w168],[w192,w2,w212,w211,w168],[w214,w0,w2,w211,w168],[w215,w0,w2,w212,w168],[w169,w182,w0,w2,w173],[w0,w216,w170,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4_2 : LevelN true s14_T 4 s14_d_4_2 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 1 [219]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_d_4 : List (List Nat) := (s14_d_4_0 ++ (s14_d_4_1 ++ s14_d_4_2))
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := (LevelN_append s14_l_4_0 (LevelN_append s14_l_4_1 s14_l_4_2))
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 47 = s14_d_4.length := rfl
def s14_d_5_0 : List (List Nat) := [[w93,w0,w2,w10,w168,w217],[w98,w0,w2,w187,w10,w217],[w6,w2,w218,w15,w168],[w6,w2,w219,w15,w4,w168],[w6,w2,w15,w4,w168,w220],[w221,w6,w2,w15,w4,w168],[w222,w6,w2,w15,w4,w168],[w98,w0,w2,w10,w176,w168],[w152,w2,w4,w187,w176,w168],[w152,w2,w4,w176,w168],[w223,w0,w2,w224,w10,w168],[w0,w225,w226,w2,w10,w168],[w227,w0,w2,w4,w176,w168],[w30,w0,w2,w10,w176,w168],[w0,w2,w228,w10,w176,w168],[w229,w0,w2,w10,w176,w168],[w230,w2,w15,w4,w10,w168],[w230,w2,w15,w4,w168],[w0,w2,w15,w17,w168,w178],[w0,w2,w15,w4,w187,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_0 : LevelN true s14_T 5 s14_d_5_0 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 58 [4396586360689095617,698125610476179373,1117160442714340747,3110843910513176744,13199945997273796411,14829565889853001201,18561078507051837]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_1 : List (List Nat) := [[w227,w0,w2,w15,w4,w178],[w0,w2,w218,w15,w168,w178],[w0,w2,w219,w15,w4,w178],[w221,w0,w2,w15,w4,w178],[w169,w2,w13,w10,w168,w178],[w9,w0,w2,w10,w168,w178],[w179,w0,w2,w13,w10,w168],[w231,w0,w2,w4,w10,w178],[w232,w2,w15,w4,w10,w168],[w232,w2,w15,w4,w168],[w0,w181,w2,w13,w17,w168],[w182,w0,w2,w15,w17,w168],[w182,w0,w2,w15,w4,w187],[w227,w182,w0,w2,w15,w4],[w182,w0,w2,w218,w15,w168],[w182,w0,w2,w219,w15,w4],[w221,w182,w0,w2,w15,w4],[w182,w0,w2,w4,w233,w10],[w234,w182,w0,w2,w17,w10],[w169,w182,w2,w13,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_1 : LevelN true s14_T 5 s14_d_5_1 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 46 [5906190875456549104,2246653141724281615,2277481328423022004,12614329931427419674,11671019125380627760,3855]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_2 : List (List Nat) := [[w9,w182,w0,w2,w10,w168],[w231,w182,w0,w2,w4,w10],[w169,w2,w15,w168],[w235,w2,w15,w4,w168],[w0,w2,w15,w236,w4,w168],[w237,w0,w2,w15,w4,w168],[w0,w2,w15,w4,w168,w238],[w0,w2,w239,w15,w4,w168],[w0,w2,w219,w4,w168,w220],[w221,w222,w0,w2,w4,w168],[w169,w2,w13,w10,w168,w184],[w169,w2,w13,w185,w10,w168],[w227,w231,w0,w2,w4,w168],[w221,w231,w0,w2,w4,w168],[w0,w2,w17,w240,w168],[w169,w35,w2,w10,w168,w178],[w179,w35,w0,w2,w10,w168],[w35,w0,w181,w2,w17,w168],[w169,w35,w182,w2,w10,w168],[w152,w2,w172,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_2 : LevelN true s14_T 5 s14_d_5_2 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 72 [3690630408551015674,14773988217381793741,1225156815548887280,13974881828531730129,11025358147311499567,1294517777892291040,538078412923805612,182580016]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_3 : List (List Nat) := [[w7,w194,w152,w2,w187,w168],[w152,w2,w4,w187,w241,w168],[w242,w7,w152,w2,w187,w168],[w0,w226,w2,w224,w10,w168],[w93,w152,w0,w2,w168,w178],[w182,w93,w152,w0,w2,w168],[w93,w0,w2,w243,w10,w168],[w93,w0,w2,w244,w10,w168],[w245,w93,w0,w2,w168],[w246,w0,w2,w10,w168,w178],[w247,w0,w2,w10,w168,w178],[w93,w232,w2,w10,w168],[w196,w98,w0,w2,w10,w168],[w98,w152,w0,w2,w187,w178],[w248,w0,w2,w243,w10,w168],[w19,w98,w0,w244,w10,w168],[w98,w0,w2,w10,w249,w168],[w19,w191,w0,w2,w10,w168],[w19,w232,w98,w2,w10,w168],[w189,w0,w2,w10,w168,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_3 : LevelN true s14_T 5 s14_d_5_3 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 43 [12806685529695534623,1953282138218904594,8194923431440780663,17367850151692671863,22]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_4 : List (List Nat) := [[w191,w230,w0,w2,w10,w168],[w191,w0,w2,w187,w10,w178],[w191,w0,w2,w211,w10,w168],[w190,w191,w0,w2,w10,w168],[w189,w0,w2,w10,w168],[w191,w0,w2,w10,w24,w168],[w250,w0,w2,w10,w251,w168],[w237,w194,w0,w2,w10,w168],[w194,w0,w2,w252,w187,w168],[w193,w152,w0,w2,w4,w168],[w237,w0,w2,w253,w10,w168],[w194,w0,w2,w10,w168,w254],[w152,w0,w2,w4,w187,w254],[w194,w0,w31,w2,w168,w255],[w196,w194,w0,w2,w10,w168],[w194,w0,w2,w187,w255],[w152,w0,w2,w256,w10,w168],[w197,w152,w0,w2,w10,w168],[w194,w152,w0,w2,w187,w178],[w195,w152,w0,w2,w4,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_4 : LevelN true s14_T 5 s14_d_5_4 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 70 [18091436045202037547,1779451231624165825,5515749618653138417,211892915951681311,3434622738873121082,3432053532286589457,13560082784385202705,3002778362]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_5 : List (List Nat) := [[w196,w152,w0,w2,w4,w187],[w152,w0,w2,w257,w4,w187],[w242,w258,w152,w0,w2,w168],[w259,w0,w2,w224,w10,w168],[w260,w259,w0,w2,w10,w168],[w152,w230,w2,w4,w187,w178],[w152,w230,w2,w4,w211,w168],[w207,w152,w2,w224,w10,w168],[w207,w152,w2,w4,w187,w178],[w207,w152,w2,w4,w211,w168],[w152,w0,w2,w224,w187,w178],[w242,w152,w0,w2,w187,w178],[w30,w152,w0,w2,w187,w178],[w152,w2,w4,w187,w261,w178],[w235,w152,w2,w4,w187,w178],[w260,w152,w0,w2,w187,w178],[w0,w262,w2,w4,w187],[w242,w182,w152,w0,w2,w187],[w30,w182,w152,w0,w2,w187],[w0,w2,w4,w263,w251,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_5 : LevelN true s14_T 5 s14_d_5_5 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 28 [12334228099405845242,16872446639091158107,68642290482723650,1]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_6 : List (List Nat) := [[w152,w2,w4,w261,w251,w168],[w235,w264,w152,w2,w4,w168],[w0,w200,w2,w224,w10,w168],[w260,w0,w200,w2,w10,w168],[w265,w0,w200,w2,w10,w168],[w266,w0,w200,w2,w10,w168],[w267,w0,w2,w243,w10,w168],[w268,w2,w269,w4,w10,w168],[w270,w268,w2,w4,w10,w168],[w0,w2,w271,w204,w10,w168],[w272,w0,w2,w204,w10,w168],[w273,w0,w244,w4,w10,w168],[w0,w274,w2,w244,w17,w168],[w0,w274,w2,w17,w168],[w0,w275,w4,w10,w249,w168],[w276,w277,w0,w2,w10,w178],[w277,w0,w2,w224,w10],[w276,w277,w0,w2,w10],[w278,w277,w0,w4,w10,w168],[w277,w279,w0,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_6 : LevelN true s14_T 5 s14_d_5_6 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 50 [3110609946555192520,10023854923356446491,14812553918947226098,13237622448224676813,11237527494792032451,1043796190093115]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_7 : List (List Nat) := [[w169,w0,w2,w280,w10,w168],[w0,w2,w280,w10,w168],[w206,w0,w2,w17,w168,w178],[w281,w0,w2,w10,w168,w178],[w179,w230,w0,w2,w10,w168],[w282,w0,w2,w4,w187,w178],[w0,w2,w283,w10,w168,w178],[w179,w207,w0,w2,w10,w168],[w284,w207,w2,w4,w10,w168],[w169,w0,w2,w10,w184,w178],[w169,w0,w2,w185,w10,w178],[w169,w0,w2,w10,w168,w285],[w169,w0,w2,w167,w10,w168],[w0,w2,w167,w10,w168,w178],[w0,w2,w167,w10,w168],[w208,w0,w2,w10,w168,w178],[w179,w0,w2,w187,w10,w178],[w179,w0,w2,w211,w10,w168],[w0,w38,w224,w10,w168,w178],[w0,w2,w224,w10,w286,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_7 : LevelN true s14_T 5 s14_d_5_7 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 56 [1706866121661460915,15812622056936117504,8380921795171041071,13623197522545934263,9201330205351997873,15785594662551924799,2825051]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_8 : List (List Nat) := [[w0,w2,w224,w10,w287,w168],[w136,w0,w2,w224,w187,w178],[w136,w0,w2,w224,w211,w168],[w0,w2,w224,w10,w288,w168],[w289,w0,w4,w187,w10,w178],[w0,w2,w212,w10,w290,w168],[w291,w0,w2,w211,w10,w168],[w136,w0,w2,w212,w211,w168],[w0,w2,w212,w211,w24,w168],[w169,w0,w2,w292,w168],[w169,w293,w0,w2,w10,w168],[w169,w0,w181,w2,w168],[w169,w294,w0,w2,w10,w168],[w169,w182,w0,w2,w10,w184],[w0,w2,w183,w10,w168,w184],[w169,w0,w2,w295,w183,w168],[w296,w169,w0,w2,w10,w168],[w0,w216,w2,w185,w10,w168],[w169,w0,w2,w10,w168,w297],[w169,w171,w0,w2,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_8 : LevelN true s14_T 5 s14_d_5_8 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 50 [3103777474325785371,5708017030250174225,1275363123771033334,526881406230438385,18426327503428107472,203422596]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5_9 : List (List Nat) := [[w169,w0,w2,w173,w168,w184],[w169,w0,w2,w170,w10,w168],[w298,w2,w4,w10,w261,w168],[w264,w0,w299,w4,w10,w168],[w300,w0,w2,w301,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5_9 : LevelN true s14_T 5 s14_d_5_9 := levelStep_fast (nl := 47) (nx := s14_x_4) (decHints s14_P 9 [11231198818856357836,39707]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_d_5 : List (List Nat) := (((s14_d_5_0 ++ s14_d_5_1) ++ (s14_d_5_2 ++ (s14_d_5_3 ++ s14_d_5_4))) ++ ((s14_d_5_5 ++ s14_d_5_6) ++ (s14_d_5_7 ++ (s14_d_5_8 ++ s14_d_5_9))))
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := (LevelN_append (LevelN_append (LevelN_append s14_l_5_0 s14_l_5_1) (LevelN_append s14_l_5_2 (LevelN_append s14_l_5_3 s14_l_5_4))) (LevelN_append (LevelN_append s14_l_5_5 s14_l_5_6) (LevelN_append s14_l_5_7 (LevelN_append s14_l_5_8 s14_l_5_9))))
def s14_x_5 := toC16 s14_d_5
set_option maxHeartbeats 0 in
theorem s14_n_5 : 185 = s14_d_5.length := by decide +kernel
def s14_d_6_0 : List (List Nat) := [[w146,w98,w0,w2,w10,w168],[w146,w0,w2,w17,w168],[w227,w146,w0,w2,w4,w168],[w302,w0,w2,w4,w168],[w303,w0,w2,w4,w10,w168,w217],[w98,w0,w2,w10,w168,w217],[w0,w2,w17,w10,w168,w217],[w0,w2,w4,w187,w10,w217],[w0,w2,w4,w304,w10,w168],[w305,w2,w4,w10,w168],[w6,w2,w15,w4,w168],[w93,w6,w0,w2,w10,w168],[w6,w98,w0,w2,w187,w10,w168],[w227,w6,w98,w0,w2,w10,w168],[w6,w152,w2,w4,w187,w168],[w223,w0,w2,w4,w10,w168,w178],[w223,w0,w2,w4,w10,w168],[w182,w6,w0,w4,w10,w168,w178],[w6,w0,w2,w224,w10,w168,w178],[w182,w0,w226,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_0 : LevelN true s14_T 6 s14_d_6_0 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 447 [8591946912609564443,33517408234544315,1225291368538360511,509435079689417003,1731635164827623538,13911900865931842066,6944552309381009681,5899822581448515841,5799230045224464647,1114482931093804640,10060040698892236665,11286287589737235431,226061935314586188,12804326524843195184,655582217677681085,7687654309773484272,14526510524309145634,12790516169906991380,2166989169416149777,9257998957405573209,554077994281382016,6159613364571276549,578716070207534459,578721382704613384,3521686864672315400,15357016293092946901,12499584134629546163,13508845537335038951,8799883784724839127,14679343309784747963,9843104740572608377,9293420954397910264,2055894182793623567,12908220354273818140,7032671752315581295,6341215095853764659,5964458584794149000]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_1 : List (List Nat) := [[w0,w226,w2,w4,w10,w168],[w0,w2,w4,w187,w10,w176,w168],[w0,w2,w4,w10,w176,w168],[w227,w6,w0,w2,w4,w187,w168],[w19,w0,w2,w15,w4,w168],[w234,w19,w0,w2,w4,w10,w168],[w230,w2,w13,w4,w10,w168],[w0,w2,w15,w4,w10,w168,w178],[w0,w2,w15,w4,w168,w178],[w0,w2,w306,w4,w10,w178],[w0,w2,w13,w17,w10,w168,w178],[w0,w2,w13,w4,w187,w10,w178],[w227,w0,w2,w13,w4,w10,w178],[w0,w2,w13,w4,w211,w10,w168],[w232,w2,w13,w4,w10,w168],[w0,w181,w2,w13,w4,w10,w168],[w182,w0,w2,w15,w4,w10,w168],[w182,w0,w2,w15,w4,w168],[w234,w182,w0,w2,w4,w10],[w182,w0,w2,w13,w17,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_1 : LevelN true s14_T 6 s14_d_6_1 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 365 [3961822441274421810,1957706097191139631,5730927283662952849,18023274420178457538,12912438645364415921,1957688982820651322,10385170006521372459,3688754150161463557,1194328258209368193,1713928692797282350,2841967299082831377,795959544727145250,12997304763917949787,16280914640710015509,13261835054436063791,807221652725420208,11170890463163976451,7898026912498446703,4254506369951667921,4899991601073369867,2284169105834482491,12767508346607192753,314033586119327939,17514864725877376367,802543766301033229,17343937356313440738,3543530678533648338,2102959059405836131,17777487570062283178,3678100818371779554,1918827677237893555,12685245454169739629,310471270501124873,12733283302758116126,2268727027711087600,4568588402083767030,1]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_2 : List (List Nat) := [[w182,w0,w2,w13,w4,w187,w10],[w227,w182,w0,w2,w13,w4,w10],[w0,w2,w218,w15,w10,w168],[w0,w2,w15,w17,w168],[w0,w2,w15,w4,w187,w168],[w227,w0,w2,w15,w4,w168],[w0,w2,w15,w252,w4,w168],[w307,w0,w2,w15,w4,w168],[w0,w2,w218,w15,w168],[w0,w2,w219,w15,w4,w168],[w0,w2,w15,w4,w168,w220],[w221,w0,w2,w15,w4,w168],[w222,w0,w2,w15,w4,w168],[w0,w2,w4,w233,w10,w168],[w234,w0,w2,w17,w10,w168],[w169,w2,w13,w10,w168],[w9,w0,w2,w10,w168],[w235,w2,w13,w4,w187,w10,w168],[w235,w2,w13,w4,w10,w168],[w231,w0,w2,w4,w187,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_2 : LevelN true s14_T 6 s14_d_6_2 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 475 [7430715045648921520,16366633228079183467,720868415134465041,1880836937717297425,3329127066690402842,2234186766293668000,3655464031038091009,5519592820434903457,698117655505343249,3536191096539308529,275618412929881521,8970112809997238683,11974529691981794440,1200836261831253672,1879926129117113872,11639582326656531083,14810294020599898368,15556403926156710093,1643934179024647926,15479420506971574432,6679113237349362970,1496905250412245297,1895470356323436976,8949191503500971793,12295364582345214467,3679749558119094893,17083554499707646013,14956223552296186188,1779237003178582839,1879384582178395866,11170546872078356367,1347054239881325328,153155584669202718,12962232263530765083,537291178110817269,14697226866334841299,3386758630123243383,3596061506660713266,13032771722824332059,16365759074147679677,15790729369826822665,2720737198230187450,7356003609349348398,27641590482]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_3 : List (List Nat) := [[w231,w0,w2,w4,w10,w168],[w227,w0,w2,w13,w4,w187,w168],[w0,w2,w17,w10,w168,w308],[w0,w2,w4,w240,w10,w168],[w0,w2,w4,w309,w10,w168],[w35,w93,w0,w2,w10,w168],[w35,w98,w0,w2,w187,w10,w168],[w227,w35,w98,w0,w2,w10,w168],[w35,w0,w2,w17,w10,w168,w178],[w35,w0,w2,w4,w187,w10,w178],[w227,w35,w0,w2,w4,w10,w178],[w35,w0,w2,w4,w211,w10,w168],[w35,w0,w181,w2,w4,w10,w168],[w35,w182,w0,w2,w17,w10,w168],[w35,w182,w0,w2,w4,w187,w10],[w227,w35,w182,w0,w2,w4,w10],[w169,w35,w2,w10,w168],[w0,w2,w4,w187,w10,w310,w168],[w311,w0,w2,w4,w187,w10,w168],[w35,w2,w4,w187,w10,w261,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_3 : LevelN true s14_T 6 s14_d_6_3 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 234 [1957705858022380338,6670738255115787711,7417676660167421726,3458895797835510625,12689867157609119792,12693686961243692465,4680032340554000,8003225408501385995,10481870542352679192,12761822219663384978,6598302504187966129,8419328971399846800,8623635142403780986,3618079831800088327,2311718979506481487,7660448169600396048,815051454484054819,16662728301489125182,10732267074196765378,2310412657362777328]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_4 : List (List Nat) := [[w235,w35,w2,w4,w187,w10,w168],[w227,w35,w0,w2,w4,w187,w168],[w0,w148,w2,w4,w187,w168],[w0,w2,w17,w10,w168,w312],[w0,w2,w4,w187,w10,w312],[w0,w2,w4,w313,w10,w168],[w7,w194,w152,w2,w10,w168],[w7,w152,w2,w4,w187,w168],[w0,w226,w2,w4,w10,w168,w178],[w182,w7,w0,w4,w10,w168,w178],[w7,w0,w2,w224,w10,w168,w178],[w182,w223,w0,w2,w4,w10,w168],[w0,w2,w89,w10,w168],[w0,w2,w4,w187,w10,w241,w168],[w0,w2,w4,w10,w241,w168],[w227,w7,w0,w2,w4,w187,w168],[w93,w152,w0,w2,w168],[w93,w314,w0,w2,w10,w168],[w315,w93,w0,w2,w10,w168],[w93,w0,w316,w2,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_4 : LevelN true s14_T 6 s14_d_6_4 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 348 [1373935525698933041,6789766326267679507,12807588307702624256,14066366453428852877,9919888156816769157,770257588852148571,10608543462887436721,8303009848304300824,10876201498768497198,4049632409678306442,9800019926150901640,12737030750811961002,16384156741073091923,16418773058423829377,9259641670034562309,15826473392475943603,9639331070366397178,3106225973172052760,1375448611672894235,15524391089559984955,10022956181685892986,17931767518221491687,8707629571804542916,8698552792206963066,12040276354918217585,12479046684233333463,4362735780151673174,10169058589956272236,10172661049997503674,9276859]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_5 : List (List Nat) := [[w93,w0,w2,w10,w168,w178],[w317,w93,w0,w2,w10,w168],[w182,w93,w0,w2,w10,w168],[w98,w0,w2,w252,w10,w168],[w98,w0,w2,w10,w168,w255],[w98,w152,w0,w2,w10,w168,w178],[w182,w98,w152,w0,w2,w10,w168],[w98,w152,w0,w2,w187,w168],[w98,w0,w2,w243,w10,w168],[w318,w98,w0,w2,w10,w168],[w19,w98,w314,w0,w2,w10,w168],[w98,w0,w2,w244,w10,w168],[w98,w0,w2,w319,w10,w168],[w315,w19,w98,w0,w2,w10,w168],[w98,w0,w2,w10,w168,w320],[w98,w0,w2,w10,w168,w321],[w322,w98,w0,w2,w10,w168],[w19,w98,w0,w2,w10,w168,w178],[w19,w182,w98,w0,w2,w10,w168],[w0,w2,w323,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_5 : LevelN true s14_T 6 s14_d_6_5 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 467 [4362814799818255531,8826714898794410945,14901200380134930650,8159462702419941918,13315122826777778090,4340374596102454359,13539218765179960177,14036513240970338700,1061597973852177650,12059075983491314151,4224552886184945527,8824656808169898147,12283772981219127735,11793410809374835943,13233540256398746531,12284214925776812664,1445590566993438519,5494352756346765772,3875364701261674947,12268076135404061516,8491245844697652087,5524312262109461359,12690705832677150643,8160086893299958987,8413321670172134327,8031918635568549067,17345456407818499964,14064825930582039667,8600874144746289010,5480439874487248827,8223425352189607287,17072208678422527820,10060068618053065755,1075282856923641655,2448775401397333706,14083733164420870687,5834911175650845177,13900564491576199690,14540922217412276665,14608335358012279246,14680550939399802046,14751609899068816108,626047971532414468,486507509344415883,12950307094082400443,540653451133416]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_6 : List (List Nat) := [[w245,w98,w0,w2,w10,w168],[w191,w0,w2,w10,w168,w178],[w191,w0,w2,w10,w168],[w98,w230,w0,w2,w10,w168,w178],[w98,w0,w2,w187,w10,w178],[w227,w98,w0,w2,w10,w178],[w98,w0,w2,w211,w10,w168,w178],[w98,w0,w2,w211,w10,w168],[w98,w0,w2,w292,w10,w168],[w232,w98,w2,w10,w168],[w98,w0,w181,w2,w10,w168],[w227,w182,w98,w0,w2,w10],[w235,w98,w2,w10,w168],[w98,w0,w2,w10,w251,w168],[w98,w0,w2,w324,w10,w168],[w194,w0,w2,w252,w10,w168],[w152,w0,w31,w252,w4,w168],[w237,w152,w0,w2,w4,w10,w168],[w152,w0,w2,w252,w4,w187,w168],[w0,w2,w253,w252,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_6 : LevelN true s14_T 6 s14_d_6_6 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 466 [3970920925988237745,13532098277780725875,801083552190673169,13814686119054610107,4674608442713239999,11501230215514407870,3137773759440210376,10086809226189672075,16771326641133166382,11521349078946680313,14537869984228684726,4283121118922912697,17560583053287156907,4317891820223786083,1063888257332978207,17072208677550607546,18153071788164881564,17049679227105103183,1779406401108119964,1063109324147462539,11595922333248580795,5832642068904778988,12930803547633554703,3108322778153136,8266209548661726461,12732212592025528107,3367350274124676027,1373370226020653841,843513930812814095,13527891940270468283,12592886649260324043,3132178478686495674,2197546469785760439,13491442784350747468,2012242872676072238,8700760463984237371,17054782057161343859,9153555281774361776,13509597909157982640,3527140662744659767,8609887621904120586,2196136464007984551,9199643479154233360,14771826004140400545,11608768894791717325,15756400339680434448,11721357310357711005,730192313320122234,2934728113662474,179960379]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_7 : List (List Nat) := [[w0,w2,w236,w252,w4,w10,w168],[w237,w0,w2,w252,w4,w10,w168],[w152,w0,w2,w4,w10,w168,w254],[w118,w194,w0,w2,w10,w168],[w118,w152,w0,w2,w4,w187,w168],[w194,w0,w2,w10,w168,w255],[w194,w152,w0,w31,w2,w168],[w194,w152,w0,w316,w2,w10,w168],[w194,w152,w0,w2,w10,w168,w178],[w317,w194,w152,w0,w2,w10,w168],[w182,w194,w152,w0,w2,w10,w168],[w194,w152,w0,w2,w187,w168],[w0,w2,w325,w4,w10,w168],[w152,w0,w31,w2,w4,w168,w255],[w196,w152,w0,w2,w4,w10,w168],[w152,w0,w2,w4,w187,w168,w255],[w152,w0,w2,w4,w187,w255],[w196,w0,w2,w4,w10,w168],[w0,w2,w326,w4,w10,w168],[w152,w0,w2,w257,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_7 : LevelN true s14_T 6 s14_d_6_7 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 350 [7684389000419980726,3241086839804260767,8111486451165305509,12694785541338461135,237591891518566011,12067292839728401567,11709181436319977695,4186130217436836000,14757676736810990138,3472328969944092108,16154416043051188429,551565006574338290,8826667667901098752,8870526281324032890,5721289459902156220,13033923973614747900,2252065007266277884,13846396612440344,8588982563664621919,3111190313002492897,11829284646029433643,3506634217745289855,1083953593439658130,11646622086492954820,1232488600627060497,13448368253811952378,11534387806192448177,14218109607071209978,8590108462666812912,1275278120826811361,1876496716844892569,29656802243514]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_8 : List (List Nat) := [[w327,w152,w0,w31,w2,w4,w168],[w327,w152,w0,w2,w4,w187],[w0,w2,w257,w4,w10,w168],[w258,w152,w0,w2,w4,w168],[w0,w2,w328,w4,w10,w168],[w329,w0,w2,w4,w10,w168,w178],[w259,w0,w2,w4,w10,w168,w178],[w259,w0,w2,w4,w10,w168],[w152,w230,w2,w4,w10,w168,w178],[w207,w152,w2,w4,w10,w168,w178],[w152,w0,w2,w224,w10,w168,w178],[w152,w0,w2,w4,w187,w168,w178],[w152,w0,w2,w4,w187,w178],[w152,w0,w2,w4,w211,w168,w178],[w152,w0,w2,w4,w211,w168],[w330,w0,w2,w4,w10,w168],[w152,w0,w2,w4,w292,w168],[w317,w152,w0,w2,w4,w187,w168],[w0,w262,w2,w4,w10,w168],[w152,w0,w181,w2,w4,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_8 : LevelN true s14_T 6 s14_d_6_8 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 368 [11070307132491682211,12407998729642172833,12876549681637340083,4224908687038322945,13295381743497382291,12252785590562455728,11723346717445225472,1901522429689932587,17436619624731527850,11650992595434524487,406336830107684395,2734479037495459489,17921053664383005535,9161924785786486615,13093024893678935844,12370122966091813045,4578096330842108255,6337232517258492662,6583005135857730560,12329143929365542385,14447929346418086299,10608678698111537940,12878653479846942656,12297261001146446258,1247762148000639488,3544627060824802067,410086963216384049,1953331247512697145,1901531906410986027,1374549697069623968,1240197520941980083,277446183043]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_9 : List (List Nat) := [[w182,w152,w0,w2,w4,w187],[w0,w2,w4,w187,w263,w168],[w152,w2,w4,w187,w261,w168],[w235,w152,w2,w4,w187,w168],[w152,w0,w2,w4,w187,w251,w168],[w264,w152,w0,w2,w4,w187,w168],[w331,w0,w2,w4,w10,w168],[w0,w2,w332,w4,w10,w168],[w0,w200,w2,w4,w10,w168,w178],[w0,w200,w2,w4,w10,w168],[w23,w230,w2,w4,w10,w168,w178],[w23,w230,w2,w4,w10,w168],[w23,w0,w2,w224,w10,w168,w178],[w333,w0,w2,w4,w10,w168],[w23,w232,w2,w4,w10,w168],[w0,w2,w334,w243,w10,w168],[w0,w2,w335,w243,w4,w10,w168],[w0,w2,w335,w4,w10,w168],[w336,w0,w2,w4,w10,w168],[w0,w2,w243,w17,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_9 : LevelN true s14_T 6 s14_d_6_9 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 381 [691670543730687908,17586424897556713318,3873959123661898887,1904482142496747673,756324456742465044,6634167418172471425,6554110959853017505,6691689311366104671,44675948813044801,12805340892468872623,12731732640849310386,2531217268727461296,3106106308728763315,1131276042416892827,10555019909081538115,12806969836389141394,1842283594799313585,15147212697372667987,3870195314129051826,6578909185397331827,12910014844159569755,1842283594791991253,12733473728064324406,2605775721207040800,2572595704850360178,13025469797250509613,5489088742780030899,1813051882422341953,1957705822313230612,1311410887802401041,3535802556467581366,8296512463966056892,6907144256924821095,3529469266472320439,66]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_10 : List (List Nat) := [[w19,w318,w0,w2,w4,w168],[w318,w0,w2,w17,w168],[w268,w2,w4,w10,w168],[w0,w2,w204,w4,w10,w168],[w0,w337,w2,w4,w10,w168],[w338,w0,w2,w4,w10,w168],[w19,w0,w2,w4,w263,w168],[w0,w339,w2,w4,w10,w168],[w182,w0,w2,w4,w263,w168],[w340,w0,w2,w17,w10,w168],[w340,w0,w2,w4,w187,w10,w168],[w341,w0,w2,w10,w168],[w0,w2,w17,w263,w168],[w0,w2,w4,w10,w251,w168,w342],[w0,w2,w4,w10,w343,w168],[w0,w2,w344,w263,w10,w168],[w0,w2,w4,w263,w343,w168],[w338,w0,w2,w4,w263,w168],[w0,w2,w344,w263,w168],[w0,w2,w244,w4,w319,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_10 : LevelN true s14_T 6 s14_d_6_10 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 519 [1226686734995035409,3103368689108456640,8225562908409533105,1303304326144729697,10055166562576887990,4795079224181679682,2622298278989161574,4919004675356959462,3106106591430338857,12335809155636051327,2541168438616933424,3110593346907355958,1460964048208761115,1153399460139242035,1203359474523354642,811029532234694170,6968110286810185985,11029793442962285110,5022651798872535809,4661419135523098385,4904209730043396107,689362845404750699,1935491233554301446,3688926842098944432,16369419004483055643,723359632985010865,18319195973412565211,409845845740023808,1563220946191070004,13311531759195265556,11144635808883407283,1993424545761170330,10638394722545217978,74881017856037011,1878910139179798794,1169311056102300186,1878018224745484560,1203360113302177978,1157623109491105306,72074086978883856,12466229029774229770,52277491792811441,266569]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_11 : List (List Nat) := [[w315,w0,w31,w244,w4,w10,w168],[w315,w19,w0,w244,w4,w10,w168],[w315,w0,w274,w2,w4,w10,w168],[w315,w345,w0,w2,w4,w10,w168],[w0,w31,w244,w4,w10,w168],[w19,w0,w244,w4,w10,w168],[w0,w274,w2,w244,w4,w10,w168],[w0,w274,w2,w4,w10,w168],[w345,w0,w2,w4,w10,w168],[w0,w2,w244,w17,w10,w168],[w0,w2,w244,w4,w187,w10,w168],[w0,w275,w2,w4,w319,w10,w168],[w315,w346,w0,w2,w4,w10,w168],[w315,w19,w0,w275,w4,w10,w168],[w315,w0,w2,w4,w10,w249,w168],[w0,w2,w4,w319,w10,w249,w168],[w0,w2,w4,w10,w249,w168],[w347,w0,w2,w4,w319,w10,w168],[w315,w0,w348,w2,w4,w10,w168],[w0,w348,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_11 : LevelN true s14_T 6 s14_d_6_11 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 257 [1716038382555111458,12957930010196852067,6582992766715599600,13891680233221619097,11212683196421886128,17401235586840106969,10459958754047046058,9034678322812627739,1311418103210963217,7147512891999722395,2172832214841102668,2007438969467010429,3675387535720127151,1228251705005276454,9299791479843070313,17868515109822928921,81368433290265232,16256227918318517871,3106246910881762801,412520893568985883,12926217343356811705,12876276367789117616,565155792816771506]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_12 : List (List Nat) := [[w315,w349,w0,w2,w4,w10,w168],[w315,w0,w2,w4,w10,w251,w168],[w19,w0,w350,w4,w10,w168],[w351,w0,w2,w4,w10,w168],[w0,w2,w350,w17,w10,w168],[w0,w2,w352,w10,w168],[w353,w2,w4,w10,w168],[w0,w31,w2,w354,w10,w168,w320],[w0,w31,w2,w224,w10,w168,w178],[w19,w0,w2,w4,w10,w168,w238],[w19,w0,w2,w4,w10,w168,w355],[w19,w356,w0,w2,w4,w10,w168],[w19,w0,w181,w2,w4,w168],[w19,w357,w0,w2,w4,w10,w168],[w19,w0,w2,w4,w211,w168],[w19,w230,w0,w2,w4,w10,w168],[w19,w232,w0,w2,w4,w10,w168],[w277,w0,w2,w4,w10,w168],[w277,w0,w2,w4,w10,w178],[w277,w0,w2,w4,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_12 : LevelN true s14_T 6 s14_d_6_12 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 373 [10025901356455004961,49740119488959283,12876277396958103817,1153215493978456498,121838100564442673,12890226132950647193,11590873117382259505,3160175824213380528,8144568476552015579,6952151549831307280,1519491058300375056,13046353424798802273,3558331962172883425,7030430289659433249,1302412280483046113,1806420203513385921,2457309639827833112,11204123689061792779,461332265527617599,1275278135681293115,795819785892286873,316991745093292981,5167171753659925590,13042574435876603166,13067270188071342256,13007668235506268918,13196073919288750080,50979991642789815,5799237397732918651,376706925904]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_13 : List (List Nat) := [[w0,w316,w2,w224,w10,w178],[w277,w0,w4,w10,w168],[w169,w0,w316,w2,w10,w168],[w0,w2,w358,w10,w168],[w359,w230,w0,w2,w10,w168,w178],[w206,w0,w2,w4,w10,w168,w178],[w182,w230,w0,w2,w4,w10,w168],[w230,w0,w2,w17,w10,w168,w178],[w230,w0,w2,w4,w187,w10,w178],[w230,w0,w2,w4,w211,w10,w168],[w206,w0,w2,w4,w10,w168],[w230,w0,w2,w4,w187,w10,w168],[w282,w0,w2,w4,w10,w168,w178],[w207,w0,w2,w17,w10,w168,w178],[w207,w0,w2,w224,w10,w168],[w207,w0,w2,w4,w187,w10,w178],[w207,w0,w2,w4,w211,w10,w168],[w232,w0,w2,w4,w10,w168,w178],[w169,w0,w2,w10,w168,w178],[w179,w0,w2,w10,w168,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_13 : LevelN true s14_T 6 s14_d_6_13 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 359 [6710608834798533045,8897718937339015019,6141568259657349583,4268116424366766860,4928141160393411669,16100487614357194086,8097595804163705377,14754320557221638915,9056877062159097964,12743779847077825968,12879650637875305229,17793939138935511821,644209995849112827,3198131000504938770,2475625813779218357,12326717380926616207,10451767726697458489,1950307888944735017,1301858563102282011,18148698048866358209,12464296423951309077,15399422583360926459,18089863842524792313,4340427820195642301,14969887893614867020,13093575722812886960,1549019446246424783,9212943283714175820,802684321431863222,18352075761713360164,12663268475726788579,4011488549276732671,12379285605054439479,13814147392578977996,17076875023662772671,6603154419977490011,411443529244160479]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_14 : List (List Nat) := [[w179,w0,w2,w10,w168],[w0,w2,w224,w10,w20,w168,w178],[w136,w0,w2,w224,w10,w168,w178],[w53,w0,w2,w224,w10,w168,w178],[w0,w2,w224,w187,w10,w178],[w0,w2,w224,w211,w10,w168],[w235,w0,w2,w4,w10,w168,w178],[w0,w2,w4,w187,w10,w261,w178],[w235,w0,w2,w4,w187,w10,w178],[w284,w0,w2,w4,w10,w168,w178],[w0,w2,w212,w211,w10,w168,w178],[w0,w2,w4,w211,w10,w290,w168],[w284,w0,w2,w4,w211,w10,w168],[w0,w2,w212,w211,w10,w168],[w360,w0,w2,w4,w187,w10,w168],[w0,w2,w17,w292,w168],[w182,w277,w0,w2,w4,w10],[w317,w169,w0,w2,w10,w168],[w317,w235,w0,w2,w4,w10,w168],[w30,w182,w232,w0,w2,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_14 : LevelN true s14_T 6 s14_d_6_14 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 321 [15792768038332119003,11462504167140698894,17705268406373838066,18227674897975270396,13668653265574641371,18089900166312687027,16505123495944010587,6628099342070576783,10328426043935866683,13093850538358060374,13772224005581222837,13059119788340300841,1520892978312563123,4349169972602519851,13268495887089517915,2015541100320807971,6862266867435375675,15776860614039763798,14245935869172929234,5515702216160556467,2382873777225249057,17371146760555983149,1603808218301158429,4329561303561612049,5832475986412704091,6558375757792366832,9513995022182189056,1735035607120358161,8897799225119867068,6031521920766189125,8575754222484322132,12322622344629371360,13862608226082074876,1816097848672821]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_15 : List (List Nat) := [[w361,w0,w2,w4,w10,w168],[w0,w181,w2,w17,w168],[w169,w182,w0,w2,w10,w168],[w169,w0,w2,w183,w10,w168],[w169,w0,w216,w2,w10,w168],[w169,w0,w2,w10,w168,w184],[w169,w0,w2,w185,w10,w168],[w0,w2,w4,w10,w261,w251,w168],[w289,w0,w2,w4,w187,w10,w168],[w0,w2,w299,w4,w187,w10,w168],[w235,w30,w0,w2,w187,w10,w168],[w235,w0,w2,w4,w10,w251,w168],[w235,w264,w0,w2,w4,w10,w168],[w0,w2,w299,w4,w10,w168],[w298,w0,w2,w4,w187,w10,w168],[w298,w0,w2,w4,w10,w251,w168],[w300,w0,w2,w4,w10,w251,w168],[w0,w2,w301,w10,w251,w168],[w362,w0,w2,w4,w187,w10,w168],[w264,w30,w0,w2,w187,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_15 : LevelN true s14_T 6 s14_d_6_15 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 396 [12876549667394103697,1243294864107573521,16361323068043264358,12760410879093229040,7026476431162026770,14035036746791786052,7398120283615852130,5702384014135267020,8102026815692211819,13220120407232631007,8636627670168456561,14761616920582898143,8605888366501092300,512188761572312839,535961824040546739,8601880914430774476,717891446194534799,18352012037811854199,10308417716303032456,3349778433646055387,8989034669202111119,1098605070631679771,13221931668840309750,13382505390004223421,86193568237205939,14053130360165800706,9921737549424070933,2720223815127499312,5021297265738804211,3110609802472010274,2752651109118090011,15157984411528543357,4295076296284287933,11180665155862108978,4295077501845928946,18103410900249357211,14748069559521066236,1552]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6_16 : List (List Nat) := [[w0,w2,w363,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6_16 : LevelN true s14_T 6 s14_d_6_16 := levelStep_fast (nl := 185) (nx := s14_x_5) (decHints s14_P 31 [1953192137121149474,10705508330227051819,284470981401]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_d_6 : List (List Nat) := ((((s14_d_6_0 ++ s14_d_6_1) ++ (s14_d_6_2 ++ s14_d_6_3)) ++ ((s14_d_6_4 ++ s14_d_6_5) ++ (s14_d_6_6 ++ s14_d_6_7))) ++ (((s14_d_6_8 ++ s14_d_6_9) ++ (s14_d_6_10 ++ s14_d_6_11)) ++ ((s14_d_6_12 ++ s14_d_6_13) ++ (s14_d_6_14 ++ (s14_d_6_15 ++ s14_d_6_16)))))
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s14_l_6_0 s14_l_6_1) (LevelN_append s14_l_6_2 s14_l_6_3)) (LevelN_append (LevelN_append s14_l_6_4 s14_l_6_5) (LevelN_append s14_l_6_6 s14_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s14_l_6_8 s14_l_6_9) (LevelN_append s14_l_6_10 s14_l_6_11)) (LevelN_append (LevelN_append s14_l_6_12 s14_l_6_13) (LevelN_append s14_l_6_14 (LevelN_append s14_l_6_15 s14_l_6_16)))))
def s14_x_6 := toC16 s14_d_6
set_option maxHeartbeats 0 in
theorem s14_n_6 : 321 = s14_d_6.length := by decide +kernel
def s14_d_7_0 : List (List Nat) := [[w35,w6,w2,w4,w10,w168],[w364,w0,w2,w4,w10,w168],[w146,w0,w2,w4,w10,w168],[w365,w0,w2,w4,w10,w168],[w6,w0,w2,w4,w10,w168,w217],[w0,w2,w4,w10,w168,w217],[w366,w0,w2,w4,w10,w168],[w303,w6,w0,w2,w4,w10,w168],[w303,w0,w2,w4,w10,w168],[w6,w2,w13,w4,w10,w168],[w6,w98,w0,w2,w10,w168],[w6,w152,w2,w4,w10,w168],[w23,w6,w2,w4,w10,w168],[w6,w0,w2,w4,w10,w168,w178],[w182,w6,w0,w2,w4,w10,w168],[w6,w0,w2,w17,w10,w168],[w6,w0,w2,w4,w187,w10,w168],[w227,w6,w0,w2,w4,w10,w168],[w19,w0,w2,w13,w4,w10,w168],[w0,w2,w13,w4,w10,w168,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_0 : LevelN true s14_T 7 s14_d_7_0 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1317 [153257650111493408,8865248270622926850,5799237399012724816,13067112384350408784,1947050533783632727,6125393647978087089,1184736225211535467,1175574746970988576,13913050061754945616,14056342574799592465,1346905118550102417,9604043958406959387,2387014313695048274,1518083275021689372,1088782067263951301,2025512766407778586,12803827209036657393,1953251288366656343,6246761335793210960,6944586323838967300,361701975168581664,5973558396420776534,4752793307901873746,2461260581251072501,12835792360948368163,8023997628644183,9376711377196228789,3869190979373375666,6175939599766063906,2505887436533749429,12849373515007284511,7722355811729651377,17778077569948543787,2667632467411441700,13236835955590759760,2163616062053635329,9042521610498165,12850182630888943739,2242378878005115735,13237492534356372308,7270257857566722135,8454704902092185734,4785221204736878631,7301116251649221475,7594302289513461019,6141543339261256809,7071819398614442207,7368563353230664421,3703197246085736005,5799237401707853059,554078004034162768,9464230278072698117,5419158804497627211,9778857772976683091,16653030178165995294,8608929168563337010,16686676539914809679,537981656232785075,17302560390962154175,2966062507212087211,3326029447878813726,14419503606017454631,2026094003264324065,9475635244504828959,5418431007790156592,10417318657296381107,2018105353866084380,12834163969409319040,6896507143212272424,17673632749080764341,2919752394474332149,15057170659820458787,9823893778758497624,3039751760737239496,2055184574615450163,13152310696682194972,1083261994105091670,1946455685219058957,689651083632119218,2328908704280330793,2554164562975273794,13844100654498066994,2026097931521629185,9588229652674041886,1842325764206686319,9837484914333674374,2079873794151673887,8874492633704156191,2246765089573160882,5793520368950972879,2244964914542158642,1423445929846956495,7735924613175679260,6980493628454815368,2085713917044179396,2412940400352526862,5572445431640724370,13066362368780966656,13382582665460023472,12954339417519092672,12894003755188498192,2355581981981456516,49736456569171867,6399527907097161739,13632328936338478347,12857566589024383162,3481171509713940661,15687760661035295579,16355026235133581748,137007245621023]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_1 : List (List Nat) := [[w182,w0,w2,w13,w4,w10,w168],[w0,w2,w15,w4,w10,w168],[w0,w2,w15,w4,w168],[w0,w2,w306,w4,w10,w168],[w234,w0,w2,w4,w10,w168],[w0,w2,w13,w17,w10,w168],[w0,w2,w13,w4,w187,w10,w168],[w227,w0,w2,w13,w4,w10,w168],[w307,w0,w2,w4,w10,w168],[w0,w2,w81,w4,w10,w168],[w367,w0,w2,w4,w10,w168],[w0,w2,w4,w10,w168,w308],[w368,w0,w2,w4,w10,w168],[w0,w2,w369,w4,w10,w168],[w35,w7,w2,w4,w10,w168],[w35,w98,w0,w2,w10,w168],[w35,w19,w0,w2,w4,w10,w168],[w35,w0,w2,w4,w10,w168,w178],[w35,w182,w0,w2,w4,w10,w168],[w35,w0,w2,w17,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_1 : LevelN true s14_T 7 s14_d_7_1 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1387 [836529279607189682,6848738303356744230,285916770497549533,11177383786234317568,3173642498658208523,4967666935540004140,812348925834650959,2592298977093184267,8949656877604045631,3796873896548291385,12183164106684876739,13884999048124529884,10101433429066763719,17378003042056475727,4698153473280812557,7277191175099586234,1008182557834796156,15887651586740153766,5420134154408588529,5419157272682345651,15890090038121509707,15199849784303606719,16108122324910558987,8055796928349657696,7154870400954447574,5425488126803067698,17612561318590767939,7222519857527804932,3116972829995648582,3694806116469523126,2716486706672329795,6617466486269456867,13092730140116828338,10788772491176920050,4554462258742017899,12919477900709409972,4578906570111693620,13092169927490138292,10053991769906263478,10041720141513274431,5597473180363742059,558514855074478415,3580840206854921992,5754530615779085598,8012805556636170550,14826383089421570872,14251790951776767431,6645993244972139301,18316028675454930396,4394692731050155043,10880344152533582172,7032894823192707859,18288490597747944284,2865186410120141874,3921488556142035507,3408474283512836883,15602982106786418115,14903325350738058974,17432655755375403251,15881299454710368628,15865668873346035676,946067163820265905,1668634394666381857,1301872489452540529,1853402225245465611,12401436807274500370,12866819939595452544,2314897213144215808,13844083055298152704,1945748600326783194,810685392308863665,941552288016674923,356596549326803474,10819364990703313334,2482089423763031702,5063844911676285542,16153956829886816868,153157709328288545,2308942554017693730,12731688632057886448,17554790212191677440,1956447192600330870,6582973112946197168,8570544227634689903,3110617467750145577,2965939357710688946,16317147478987254383,13093565803229982906,13093572366767500838,2322488524387200518,7782257549698408459,4638743054017430704,3110654850457668416,7568690607211946672,3342311133049660004,2340470149008543920,6319488161158791688,554034371511932851,13077192522991685755,13194264776627696983,14661313755241458546,8338264126231983991,794295220731400126,6980499092309475504,14524145272757405436,13912683624877078938,5309941920285954067,2689401782807004034,12733225038647958272,816709032562699264,840954441859726091,3621469421392583428,12733166032116196187,12732559233494223696,12734402982843101364,15687485738035401721,12437724895270393074,7144593894246867456,7616366879047726419,12845962343069278390,6134106867333548848,12733083907919628722,13132227174671780688,1955462884452456185,11153448295884074416,3604007953818067152,3620453364320905246,9271787940514833324,15123664940020290544,180411072]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_2 : List (List Nat) := [[w35,w0,w2,w4,w187,w10,w168],[w227,w35,w0,w2,w4,w10,w168],[w0,w148,w2,w4,w10,w168],[w0,w2,w4,w10,w168,w312],[w0,w370,w2,w4,w10,w168],[w7,w152,w2,w4,w10,w168],[w7,w0,w2,w4,w10,w168,w178],[w182,w7,w0,w2,w4,w10,w168],[w7,w0,w2,w17,w10,w168],[w7,w0,w2,w4,w187,w10,w168],[w227,w7,w0,w2,w4,w10,w168],[w93,w0,w2,w10,w168],[w98,w152,w0,w2,w10,w168],[w98,w314,w0,w2,w10,w168],[w315,w98,w0,w2,w10,w168],[w98,w0,w31,w2,w10,w168],[w19,w98,w0,w2,w10,w168],[w98,w0,w316,w2,w10,w168],[w98,w0,w2,w10,w168,w178],[w317,w98,w0,w2,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_2 : LevelN true s14_T 7 s14_d_7_2 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1284 [2387964518237323720,10466649774710548976,8036046574619899417,8008727931752156667,15346491385022632751,978390323789376879,441945165084298924,13380233191149842452,10001017961829454345,1842319767304465692,18189914507737150902,4543302390763218445,5997003844311763657,11759238037739189123,6526167008603753267,1347341628957465473,1534156376649184027,1261436177281077585,9951417995156868225,5419155489608125237,3685267438317122435,6175939599766073947,14035104681625474741,13068134060973690096,17776469808283079094,13367193229740849305,3685126634257090229,3761830826735782709,3200023409753011766,5051704757204399701,7234520786294707862,7369406687473980741,4072136068108273252,11710348218831876994,12637345929992775720,9991379294656013107,17909453090431074878,15375207011113929239,6582199607819744603,815350931505411397,6868093906872117381,8907411555368949120,2257093965002606677,15544096963471487789,2374211790327818889,6153442562009122133,427988567005902091,15218141578289240144,4121692723237603833,4482263813868173369,11315815027702255160,15392632276659511453,1765913378448638441,17473829197842252285,17404611015378961369,14448788444805826185,1727231827759619205,8907411554538913928,3578144584372854664,158509128526940259,12142260775263260808,4359779213667523722,7531907230339767823,9364084158823848068,3155806923175098538,4362596174181121163,14676603342334934155,12531823264101225343,17343355507481170271,8194048223140294426,14681297966307850027,8578081257496146815,12891337842618234739,14675555303831156596,6902670161776413643,1977844515053685668,8466660091160851127,8538674796055432055,13527418131172550455,1977902343416165727,8489072480741978807,8336012812823759735,13219394108884903735,17347655616365817460,11284959891067517859,12732152013399658299,14628747879108424648,3490542546514295870,14684831820409745520,14630804079485059248,12948043200361182128,792827099127415020,10037550828492693195,2446311326453865276,2446497813823089847,1221515773180429487,14630853857950613775,2164842684983753790,14630968068673576651,9795530945807174411,7812649163688779467,7782702574184529723,16631687039351318208,12685265773770508033,4255835333631982347,4304218568526973883,12698755922517536812,13535789415270693811,14967934156050249935,2016360270208371448,10127500429258136460,14898575099940238767,13221147635227013310,9218002070126697520,13899147147970917303,14460949469022368690,12968621721836811774,14970440201875999724,8084014589194075151,13596590523321598896,18160015132410473712,16149622506472325372,792645644883525809,4254559191600660656,1000119355]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_3 : List (List Nat) := [[w182,w98,w0,w2,w10,w168],[w98,w0,w2,w187,w10,w168],[w227,w98,w0,w2,w10,w168],[w152,w0,w2,w252,w4,w10,w168],[w0,w2,w252,w4,w10,w168],[w118,w152,w0,w2,w4,w10,w168],[w118,w0,w2,w4,w10,w168],[w194,w152,w0,w2,w10,w168],[w371,w0,w2,w4,w10,w168],[w152,w0,w2,w4,w10,w168,w255],[w0,w2,w4,w10,w168,w255],[w372,w0,w2,w4,w10,w168],[w327,w152,w0,w2,w4,w10,w168],[w327,w0,w2,w4,w10,w168],[w152,w0,w31,w2,w4,w168],[w152,w0,w316,w2,w4,w10,w168],[w152,w0,w2,w4,w10,w168,w178],[w317,w152,w0,w2,w4,w10,w168],[w182,w152,w0,w2,w4,w10,w168],[w152,w0,w2,w4,w187,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_3 : LevelN true s14_T 7 s14_d_7_3 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1484 [12950024978940304172,13244932244771654451,13527893761337115571,3183038040454462396,801126346794385935,12951139473788460830,4304183384138103731,12662920642500954910,12953394645489933241,13524788830559908803,142905466308259000,12948758756137332572,6902676526865281972,13527603490266934452,14644504270249391027,12951142771308870430,12955937708075430844,8773491223786208177,18136199966911742907,12951420948757585143,16209524669238276588,12953394607319551804,12820832093196890619,17999675966036232651,17056183719485480074,8478767511667984322,3038428077357698290,8613760157121913514,12371125057591166922,12198873302267142817,11311540821200356249,4223753751655776810,11803699636861118844,15191172206238877642,15887710869983997314,12807304034060570056,1991350470595914657,11369277320005977338,12834685793043865402,3300513762896923243,14602866574806405677,3250087212056025517,646857605216477857,1797624690102086218,11685330999845419898,11601467258239059834,6127432079585716474,6319306926611476912,13065094872668576539,12685320873872479494,394909530311401559,12129606704663168949,8622326734306760634,4034299373389574839,8320146287731996647,17650424132211543927,2070154785132628855,10804667664050093375,2431084329152854554,2385520979763900754,1612613097470706276,7225487258585031206,12277200789499351329,12253212269603168930,12067998466775786010,14770303400427469118,14921228320948495018,12193860623655968253,11584002401222926617,4222752036433306158,13093193002961125570,3593709063762176837,2475610204568968491,7717941306637097764,11949359011199675179,15682564852339300957,12777311689990290981,2458157371775593233,16290119253832688221,2397522161683210514,15281957156889415953,12152277126406855329,1844948875260013850,17472342745755593233,11682929134310929677,17587166407252241015,17607555268040368488,12876989503092950045,11140280516350192546,16080730471761323594,12948590180556514128,4947840139063370787,691764794132407334,17343414989153678513,1273657824197544890,46709431245893855,4431542583894409395,11065411371033890827,53773818143969296,1427989674318642433,5810278057585738086,1006474006703835264,2532787019663637303,1452481686669408387,4726819227022016813,11212655455214272516,15368267601708571381,6851201380857724859,4746691044378524203,5120014843513150964,3631060124982553579,4937227981101907762,1004620629295414964,16999814243776408903,615281834691889393,2456812609716856913,1772615131711423027,612697068914229727,8887587747365113519,12734073474297892805,17907587826803588096,5359373577544100008,3365352493972464148,7225109797405987345,17666544795857427286,4928076176409585421,821421432636831878,11044155539574768651,17373021570873282329,12775573000234825485,12784491316428870422,6691606609599565638,14371231676220359039,1639272105121111060,798475328897768515,18185325337810696127,5482039750133714808,39313]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_4 : List (List Nat) := [[w0,w2,w22,w4,w10,w168],[w137,w0,w2,w4,w10,w168],[w0,w2,w4,w10,w168,w373],[w0,w374,w2,w4,w10,w168],[w23,w0,w2,w4,w10,w168,w178],[w182,w23,w0,w2,w4,w10,w168],[w315,w314,w2,w4,w10,w168],[w314,w0,w2,w243,w4,w10,w168],[w0,w2,w243,w4,w10,w168],[w375,w314,w0,w2,w4,w10,w168],[w375,w0,w2,w4,w10,w168],[w318,w0,w2,w4,w10,w168],[w314,w2,w4,w10,w168,w342],[w314,w0,w31,w2,w4,w10,w168],[w19,w314,w0,w2,w4,w10,w168],[w314,w0,w2,w4,w10,w168,w178],[w317,w314,w0,w2,w4,w10,w168],[w314,w0,w2,w17,w10,w168],[w19,w0,w2,w4,w10,w168,w342],[w182,w0,w2,w4,w10,w168,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_4 : LevelN true s14_T 7 s14_d_7_4 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1339 [3605474895136306048,951584103437406425,626033559899683523,12685233703312478219,121793659653528320,7713329296626527245,985351590544191664,10054020055025377037,2347381805483404301,13236835955590759219,483380617695286529,6319477522793956437,5419153184947220931,5772577148513581827,13077139931240973648,3797857521368162759,3869493903620262731,10055143319655756355,812255092999986444,15587485437398529461,12996081487959048657,4807787996163453366,2718276219557463069,3799123050623087508,5423261162663097163,2158444899588256867,4807077213496428181,12948749731887457819,7225537850165672120,13454018333842367558,13095712075769645914,3772709506383400880,17344306880468529931,12745389853972079901,2582002931937754810,17504343055073816755,8133239352531608861,3891270133962478074,2536727735022062403,1363254101309403956,5814346568628277537,12881069768407583532,452064255293015616,2767147627230454788,4768857230128866338,2765815196342960610,12836985592753824356,2460131034262735648,15123683905525740323,4770515173434011426,12836115603779619618,12844864611464770096,801837348185836320,2157861988104182596,12704422737299053334,3899539354541564594,14534317084585464980,3252819517485895864,356359613823262799,4914665526525305650,8897743035594465830,6927670313547473954,12706064135654540326,10759129725604640689,361507366252873104,2314885769456209952,6126308398691188768,13077139931241403472,5066873462499384903,12766317022066122225,2623656171216640786,14343385467170247405,1301863704977367570,4762068862510241350,4688834631029973471,3595603298331543062,10055174993857954867,2644515363632735810,5418757403848230500,4765448541831292491,2623735868514698781,11030372204071814404,4630774299205246977,4928076161775461892,4721041663656158790,12855000884673012191,13050664554739738808,17386596341900199241,853166001926465053,11193050654734070852,2182762255888022356,2532223704729586443,12842898647155426883,5063809894963710760,7359781905102015243,6576393752823773362,13569283794300584112,819729901986776252,7305365409339950180,7039930431719565346,3990716221156332130,3905244452262916659,5063844911626986547,11687723829771379300,6575268716866158842,3545330584140846171,307383047844006787,12953994995568433674,799123999132029168,2355903075989610975,5480679244081873459,12951615713981760682,5815625139158562368,3193830258314069003,16581674060075823285,189023814]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_5 : List (List Nat) := [[w0,w376,w2,w4,w10,w168],[w340,w0,w2,w4,w10,w168],[w0,w2,w17,w10,w168,w342],[w0,w2,w4,w187,w10,w168,w342],[w0,w2,w4,w263,w10,w168],[w0,w2,w4,w263,w168],[w315,w0,w2,w244,w4,w10,w168],[w0,w2,w244,w4,w10,w168],[w315,w0,w275,w2,w4,w10,w168],[w0,w275,w2,w4,w10,w168],[w315,w0,w2,w4,w319,w10,w168],[w0,w2,w4,w319,w10,w168],[w315,w377,w2,w4,w10,w168],[w315,w0,w31,w2,w4,w10,w168],[w315,w19,w0,w2,w4,w10,w168],[w315,w0,w316,w2,w4,w10,w168],[w315,w182,w0,w2,w4,w10,w168],[w315,w0,w2,w17,w10,w168],[w315,w0,w2,w4,w187,w10,w168],[w0,w2,w350,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_5 : LevelN true s14_T 7 s14_d_7_5 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1280 [13056783250228261712,3797461615636740916,1980223751831269406,5794820730416829776,13043837426332271301,6320054089057391878,17524438665646958715,800236351083518915,13884791786809549279,3675834961313336066,5419153387599215679,12737288650980275379,4542736772495313664,1006761497834429948,8205430719900303335,16378997374262359728,12708324770417155844,3602705838100722693,12919718317773214495,2158309652946950961,3634931796541744151,3628840486648230713,2157336808814566450,512839008832405559,12948909153194654735,6650308462561541139,5267509476027812381,3796551204894104649,3796872698233173169,1225246602968653219,16074935253959249935,2157608663396326241,6277439199221560518,580386769478005019,6706547999260078379,17384036258485573073,1847062825658429696,12919522926564060991,3797461697182043956,10055131637973562205,8205289583604183055,17298297710020309175,580393362059396893,13168313701703921679,15195796818326595030,3616990882067242791,18046450502441509495,14347889942369908509,2360525791096332100,802257225236226226,12861474413125947171,796024557674826528,11204249879560892940,13164222606569599455,17416030040256944937,13366006195188336669,13164878694405643769,875901207294691764,9027498372955319647,13043222700575849835,9358242679264845344,792676905586466821,17600262928188092962,2157420090100049949,144965113824893816,2330524894822925571,6319025631298330656,5772237410879417131,14208939660323164309,599072242030443266,13067112385961330357,2986413365614115671,4761030630121505247,12983353409648574946,3327440902481780208,6639913011227402781,1303807421192283586,6638624993004628290,2159900292439675458,4695035533993303976,12766317021805065236,1302135201414064913,15283320554272657953,12864002321239272209,4846404565473561382,10025617928789046339,5072221155510076043,9358286667370603620,5767739700280160444,12735741999037488624,2306292794313131264,4398621770620645555,804095609274369085,2092841344358003741,17474680034667139613,2158706535485789981,8655348659520510903,6704480581839830149,2092811225573630770,12981641294349972916,7358069534760845488,7782414429649237099,3616953753064471419,14462225760028855099,2181629029889745984,5964291596435371019,12980273804497797829,819870309575592741,9358266870274933860,12887945001633849891,2531923615849980449,2175840203798886179,5023118997191466532,2159588301464542498,6721257135739005768,14101997598140707163,16088623436839199520,10250908690383159169,6859862062176338736,3761689533428217016,4661372882499265355,306257144319963312,12689883652430727963,810675549310093632,4911489821209546892,3335020575805464459]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_6 : List (List Nat) := [[w378,w0,w2,w4,w10,w168],[w379,w0,w2,w4,w10,w168],[w19,w377,w0,w2,w4,w10,w168],[w377,w0,w2,w4,w10,w168,w178],[w377,w0,w2,w17,w10,w168],[w162,w0,w2,w4,w10,w168],[w19,w0,w31,w2,w4,w168],[w0,w380,w2,w4,w10,w168],[w0,w31,w2,w4,w10,w168,w320],[w0,w2,w4,w10,w168,w320],[w381,w0,w2,w4,w10,w168],[w258,w0,w31,w2,w4,w10,w168],[w258,w0,w2,w4,w10,w168],[w0,w31,w2,w4,w10,w168,w178],[w182,w0,w31,w2,w4,w10,w168],[w307,w19,w0,w2,w4,w10,w168],[w16,w19,w0,w2,w4,w10,w168],[w382,w0,w2,w4,w10,w168],[w383,w19,w0,w2,w4,w10,w168],[w383,w0,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_6 : LevelN true s14_T 7 s14_d_7_6 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1271 [13236554513747403600,9624356574981729026,5994347197729654096,3797452868048892747,382952226198063024,8887771777950516549,17386799033791091172,1346887567434979613,1847059907393794740,12769029525656089769,1241643529669914932,1447419514900754747,3680744521504744465,3684846202600560712,5063277445118634658,5211861664030999901,1842272361724186388,5335081155006499652,6617282867384113988,17776240630172274612,2532161277363201565,17560163061495891459,5351482206842948450,4049636092033249290,1954055989944333083,18316758999800951579,289367279868511234,5811515310184214342,5958292169952528645,2364559992484376619,8237084063133993730,12394504687040427344,13857664023487586512,6542254854357321738,12802622873316512269,3321854543982526464,49628659385763864,1175527532671897611,5982189128861943728,5899768602448699467,4638784584975454267,3099235984339916032,12686716447462464337,1230632101666162183,13045533209974100325,6537731370384886608,12345568642532182062,10511214087534282155,1806249180596921845,6153589194956165129,13093349139229117196,16514895938380262213,13354392645825903282,13456402411641551045,13164504075818298202,4807226143182367569,11150559436688632811,3472363640209533787,12766300528397602848,1156107755813438737,12686646404861133061,1231757932853527815,792716829873230165,1842342875713104724,7368088050581157120,389092221063807717,5287863006080865600,3126260220684322444,13066460297787892148,13150756469080805552,3338931371209965379,7230076505031009382,6128004183143769669,12322042143936154379,411323477351857067,4634303774515811413,1521758629176629317,12683263075794051317,115146429664507200,4662645430474705744,7306334229376460134,2022979642789478486,1698383797325782145,810114399775852564,2513431978347889025,17370789418420240769,1448067667434869008,1153450904365044529,1259890517252540440,3107961148139524578,2432667905873879730,2818734544384060194,16269284844494905970,2169642250838089345,13265794564640336657,1736159760700358174,4688612550894702102,12820415686475260385,4928135476783688465,9286159902760876472,4256330751091807159,1603581914873468513,6381844]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_7 : List (List Nat) := [[w0,w2,w4,w10,w168,w321],[w322,w19,w0,w2,w4,w10,w168],[w322,w0,w2,w4,w10,w168],[w0,w2,w384,w4,w10,w168],[w19,w0,w2,w4,w10,w168,w178],[w19,w182,w0,w2,w4,w10,w168],[w385,w0,w2,w4,w10,w168],[w317,w0,w316,w4,w10,w168],[w386,w0,w316,w2,w10,w168],[w245,w0,w2,w4,w10,w168],[w182,w0,w316,w2,w4,w10],[w0,w316,w2,w4,w10,w168,w178],[w0,w316,w2,w4,w10,w178],[w0,w316,w4,w10,w168,w178],[w0,w316,w2,w17,w10,w168],[w230,w0,w2,w4,w10,w168,w178],[w230,w0,w2,w4,w10,w168],[w207,w0,w2,w4,w10,w168,w178],[w317,w0,w2,w4,w10,w178],[w182,w0,w2,w4,w10,w168,w178]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_7 : LevelN true s14_T 7 s14_d_7_7 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1347 [17357089223073460712,5023119471914042381,10073359294174607400,10977695369718433924,13278218863364586632,9564665031022881665,10284141021822224572,1459651292493976593,2157524452896083729,9826320786653282761,3941245712617228353,3128613819191028529,13164332990355124523,1275632261917253262,5023118986295987212,5213833199176958232,12326733800490999473,4266637503376558769,4928176333294460702,7368426197716593766,3110654852068574308,7595713716804666038,7234545048885519460,6898031078901659206,4721045336997846965,11207640791626918804,836275182946072447,4361811303420615349,9831632526162071451,1538411491565107633,13302391532739447110,9549413708781610624,5210262206963533380,12186161465140526097,5000514679940356949,2666697249455615557,12694287756906574263,2463506426965328417,146173964811522112,4634292252911469092,5921479597806891136,8863566499638535250,4274444109735135152,8863154849341003696,7369372669751687941,30518244011631995,556106779189556603,462880537504541804,6944623057078061829,6216744598557229120,2190267863071219756,6237932234162124321,1347337230910954305,9823592244976111899,1421308852974384053,5859488110601770566,4688600457453901158,14285424916110054422,2190270826581964482,27092343127234016,5045808770066133077,8891870725807998896,6031739419231980373,6896506412574182148,6101158518133709781,316991811780307796,14390543790515709269,3334167541684028342,50947726787872326,5764801084392998267,6363679755501665029,12716759767554072053,6320093464408425735,5208509406021033461,7222379987624223814,13093572386249524806,17776240092111062368,4279640401977293341,6216728793530611003,14321974787317964885,434038832029985798,16130564288069517316,4619315995295286689,7784120302346604694,6252901066502062176,5311251782732007110,13641620480609361397,13004739836697599995,14388890425311147093,12733283342924127728,12733559269389706933,2362597460486528502,11664091497701487211,12983714361160627898,2531621464832876720,12838402932099625399,2462521076105159201,2818726903101411947,16315172373805654642,12735495708426301620,2171529840767660214,6582928907727380959,12733291675971305653,13036265034088495311,12880046492545496149,13092161321006642608,18022832522646260486,13814986134963092236,12817080828730848952,8865248271930125218,5899745801399502160,6557435123406974987,6247993538138635008,6320093353010223032,6195610712212718056,11227743617709421819,831510001115750299,6081344267651582827,13054900420311533236,1501264550830326]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_8 : List (List Nat) := [[w182,w0,w4,w10,w168,w178],[w0,w2,w17,w10,w168,w178],[w0,w2,w224,w10,w168,w178],[w0,w2,w4,w187,w10,w168,w178],[w0,w2,w4,w187,w10,w178],[w227,w0,w2,w4,w10,w178],[w0,w2,w4,w211,w10,w168,w178],[w0,w2,w4,w211,w10,w168],[w360,w0,w2,w4,w10,w168],[w0,w2,w4,w292,w10,w168],[w317,w182,w0,w2,w4,w10,w168],[w317,w182,w0,w2,w4,w10],[w317,w182,w0,w4,w10,w168],[w317,w0,w2,w17,w10,w168],[w317,w0,w2,w4,w187,w10,w168],[w182,w0,w387,w2,w4,w10,w168],[w182,w232,w0,w2,w4,w10,w168],[w232,w0,w2,w4,w10,w168],[w0,w181,w2,w4,w10,w168],[w182,w0,w2,w17,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_8 : LevelN true s14_T 7 s14_d_7_8 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 1381 [3189747992874075718,5072244003558857612,7369132930404934726,4277112581076043332,7729413242818545259,16072939132032082424,6579401416861791409,17463611021265335387,13454780451788159517,14466736574806918282,10095939309451329208,16130640542175025947,16954573429290169777,11150549536473869227,18138803550147284936,8871514846865919628,6582921135568499167,16099002759628614459,7574491317415162033,3034849702927523739,18103111566783896379,18112346357724056716,13452779007162257036,6609909823510590901,7781194571247737660,14264249249242025019,7736298082105256772,13142740140409402716,12953543553958935391,13453465770377614259,1808959085705136202,13255141353218607177,12817037532824800268,12370113836855533053,2159113984066710507,9536630957965101083,13741673488111414187,12330279355379530430,16963734338779495275,5024235887710353544,12996073808061629531,10690308245068100677,12634558801196845547,16981855847194878152,9615045327742262123,12370240197198654379,13165628882020199403,18354890166251208374,863316673344506997,16099079740077291663,9550374168003564209,6896572388058575940,12817081042639502604,6583057650445011995,13334783930495055083,2212880085818455486,10254473118595378011,2399495071500894028,17379710653068067295,9541838166385470360,1448377784934157329,10283064979639495595,12766317032461245204,1291146314702072593,13339300017991667377,7718812083327147710,1955971825154740395,660061164099293872,1410682556785163,2355417927470352165,792827600372256770,5484809461054121250,1255647842387986104,3542142822670696671,12732829245385219569,1807449490812114246,1274945685247318981,2159565018064073003,6129769565054832988,12793532041407858833,815351614108097478,4661230309908604262,5765940939746671445,3337179437093686027,6320050471785858150,11664160435838510203,382941241279852033,8897799408204121221,9248053922493374021,13282528206582906944,13058783005123115863,5063933045424589648,6031363693634541126,7225537850165670085,217019418520413270,14821588249507972098,17908722907388314047,1139342400922606621,12700357691860705276,9513867136310689797,14176278225119168584,13913983525867510923,14104909551683679363,577772403306655808,2181923409121134692,807099013198515900,15633273970377367732,10320855114633464484,12733195967343408061,13983484107069078352,12962490052442875458,4259829397079598640,6249225408689095602,11197151841692177708,7224822469554486171,15416474506323080262,1955321086550880802,3626149894610391586,14926932677945868834,4819421276972151335,2158606436278514146,2180272378299550523,9628418892852770337,3530119378493764367,5084955706430737393,12766318120584965809,17372713153687798801,7225648598231572784,7211408402981073137,4855797822133637441,14823276206021461058,16088099671056343474,14439651116218346433,5063844974590554594,5196668288173485156,5072291420235377708,6]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7_9 : List (List Nat) := [[w182,w0,w2,w4,w187,w10],[w227,w182,w0,w2,w4,w10],[w169,w0,w2,w10,w168],[w0,w2,w4,w187,w10,w261,w168],[w235,w0,w2,w4,w187,w10,w168],[w235,w0,w2,w4,w10,w168],[w0,w2,w4,w187,w10,w251,w168],[w0,w2,w4,w10,w251,w168],[w264,w0,w2,w4,w187,w10,w168],[w264,w0,w2,w4,w10,w168],[w227,w0,w2,w4,w187,w168],[w388,w0,w2,w4,w10,w168],[w0,w2,w324,w4,w10,w168],[w0,w389,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7_9 : LevelN true s14_T 7 s14_d_7_9 := levelStep_fast (nl := 321) (nx := s14_x_6) (decHints s14_P 970 [10693311635646596678,4576899022188800361,4315308200509888242,9491411422663697478,5063845213097973307,7225009955167159396,7225573034269496420,10850970734712603748,908306248413429638,901958266525900556,16263701550799930296,3134155556328169328,16104803957947025356,14732372757089317073,17432523158426798028,16103779304363477533,1025547436584389825,17391829967990700892,4619881711093748827,4961592343219111368,4329001251506502539,6636795518050620865,10685252231140319039,1242017402437105681,1843263838165949500,16072850052079391817,2149365308088104145,2158862353282713279,10250820731598140525,12849370607610122722,10561541576078797601,13038529097786532306,2111668305133728226,16087372723103351522,16293229761400798385,15122893488653016641,10168552346890345969,16231333977200803676,14142493855586773857,18300392415566214067,5384362432090440772,13301851328946608820,1007040219523549625,15123065196289670136,17598609250311183145,4290162771667924765,10282532599536205496,4317803790321052484,12948616051655040795,12949023172982913457,11150559432078519107,12346773321875671732,13913890621429931145,4966142804282487939,7862704741482970009,1243354484935302640,13971427439411487878,144962933213118699,1980223751831269461,5804108098978223440,9248053922493405525,553943511163715595,4994585791071342715,14158006289941494661,1591481926889356363,3674690565392931102,4254794694057392447,4700369582874301505,1447377403179124244,2804931069586057625,2745826563615471186,16300381472945510038,2604842440907498098,7072415462834954850,11206194354200929318,9153552234114599067,7368028667243446479,574222717512205412,13122159035115923012,7235430156204387138,7225572890124916332,2162574458060203588,289925840353558709,3099235986108515664,317795578131101051,553991504471348844,6219547296456396923,13059429586658885]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_d_7 : List (List Nat) := (((s14_d_7_0 ++ s14_d_7_1) ++ (s14_d_7_2 ++ (s14_d_7_3 ++ s14_d_7_4))) ++ ((s14_d_7_5 ++ s14_d_7_6) ++ (s14_d_7_7 ++ (s14_d_7_8 ++ s14_d_7_9))))
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := (LevelN_append (LevelN_append (LevelN_append s14_l_7_0 s14_l_7_1) (LevelN_append s14_l_7_2 (LevelN_append s14_l_7_3 s14_l_7_4))) (LevelN_append (LevelN_append s14_l_7_5 s14_l_7_6) (LevelN_append s14_l_7_7 (LevelN_append s14_l_7_8 s14_l_7_9))))
def s14_x_7 := toC16 s14_d_7
set_option maxHeartbeats 0 in
theorem s14_n_7 : 194 = s14_d_7.length := by decide +kernel
def s14_d_8 : List (List Nat) := [[w6,w0,w2,w4,w10,w168],[w0,w2,w13,w4,w10,w168],[w35,w0,w2,w4,w10,w168],[w7,w0,w2,w4,w10,w168],[w98,w0,w2,w10,w168],[w152,w0,w2,w4,w10,w168],[w23,w0,w2,w4,w10,w168],[w314,w0,w2,w4,w10,w168],[w0,w2,w4,w10,w168,w342],[w315,w0,w2,w4,w10,w168],[w377,w0,w2,w4,w10,w168],[w0,w31,w2,w4,w10,w168],[w19,w0,w2,w4,w10,w168],[w0,w316,w2,w4,w10,w168],[w0,w2,w4,w10,w168,w178],[w317,w0,w2,w4,w10,w168],[w182,w0,w2,w4,w10,w168],[w0,w2,w17,w10,w168],[w0,w2,w4,w187,w10,w168],[w227,w0,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_8 : LevelN true s14_T 8 s14_d_8 := levelStep_fast (nl := 194) (nx := s14_x_7) (decHints s14_P 1404 [13063617957813260530,2062918127036214097,5711121845788313945,17632914496151691089,17678932171954385648,2254933186391976205,17691577696509905696,1005751830057186737,2076425291513877033,12919477906946607947,3797461697182356660,1805368076543505372,15914607610902039883,13031780199831744799,3110662753848766900,14497490751148306867,5422086884622439613,15981919711674773323,10037832308264663220,16109642897082401071,3108242522424783504,8001650313837617586,824707263300509474,17506320666202153807,5413557793705632259,939880899641287858,2395645986227900173,3252039694147441199,5418062619483566802,5427316014867330379,3580841888933161771,17632915489742362699,5419155567991370596,5419155489694887694,11327876098709534543,13543877644428614997,11333605285812932509,1953296286191933909,9435570895099665195,5461541878680797003,13598987735627251135,10880344533788207612,1092573482744329007,8053840412662561786,1004913090572873515,4551251987566111577,4564959313187034357,8009457646458973990,12847431160284705318,16849928983814490916,4510424751284384753,5419212961714348754,1961668705314107211,13021228905228094283,4080062573876842929,3797381061253483339,3356511258318933579,801238214155481931,2202809875299350943,12750369003878162921,13398313765714915711,6048927085344006578,5414651337947517588,2603734734676632754,17459135581901491787,17643401581638790994,17667380450408234881,17531163917406155346,3878526393838160689,12919477906905713483,15038398264916440244,13807767536916624853,17415221070443776756,10439215507961982769,1959620761094926839,5416505557029952331,5545256974978154283,10716699365968338763,5980585849271672651,9183387497434927602,1955321086550894581,13100784369669104882,17449318959647760612,13785277331815950605,15726324436065513956,12967753064212984273,12855821939005814770,5418347886033177638,17632915906289251147,3112746781661836199,10634207296935474735,3797461730468322036,3761828724726871599,10043858052174263476,8859823964234854283,1006752753070044171,13407025756571743369,795822897857868976,1006008475937924597,803877045145242521,3125763903662897727,9176495428509808143,12653704826426715388,6295819615385030490,6989128394294124159,10173505053883694687,11067351853174599499,1982348061778751759,2440824208938857977,2270253469500841466,1040598278921012465,17752932435158274319,16822625834395301994,17370171091280105346,13479082272807260016,795822898428294320,8356086882733717189,18248396895971183428,3110733852472817933,14408452389293441717,13983646009062102420,18144886317498418518,6687683697989383674,17430151863760319852,13040392964105183153,11096516257011994301,2161111523239835679,12906743821429861283,13744563355236797515,17780123080054483198,6854748630171357000,10141470348850821322,12700677733579852989,13534086339624090577,16984752868584000498,17778499750534070751,6093292290480663304,4746524950443111711,13054617785043074902,3168446821545876306,18430149193496825707,9829668911486817771,6354104869845171979,14263954764910640984,10439167763279759247,17619973559235141579,4746595290876862305,1958148458486409470,5525707503833459515,10087569760840534345,8010984482014428191,2086371963538645241,2373976636493134324,10368399292591210284,17494109357904733685,14101546753483523147,18401513735613641794,13096219346637828018,13256203850825539217,9869233743823707675,2202789850362524863,3403587662732524831,6049525934174756819,5424394296490243775,13008634876086811129,9592100404896718803,5427364926223634911,11020799821213506735,15110617711684925684,10349223289573774015,13034814498573082268,15561833721761150644,5899505021613317620,1964333266129117439,3745921564523743481,1004514663337095327,1100768043662708697,6875661728868253902,16210342089819375291,782012308]) s14_cfg s14_l_7 s14_n_7 rfl (by decide +kernel)
def s14_x_8 := toC16 s14_d_8
theorem s14_n_8 : 20 = s14_d_8.length := rfl
def s14_d_9 : List (List Nat) := [[w0,w2,w4,w10,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_9 : LevelN true s14_T 9 s14_d_9 := levelStep_fast (nl := 20) (nx := s14_x_8) (decHints s14_P 43 [2241579815249443087,17663004578803671732,12876275325674344353,2283870504564748722,1957888199701296636,10457124255464893227,40479]) s14_cfg s14_l_8 s14_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 10 := lowSearch s14_B s14_l_9 (by decide +kernel)

def stop_T : Nat := 1104601629471956734
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,41,57),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3674993371882992384,7,[0,2,4,5],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,10,[5,0,4,3,2],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
def stop_Z : List SliceD := [(3674993371882992384,7,[0,2,4,5],false),(3689348814741910323,10,[5,0,4,3,2],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[],[1,2,4,5,7,9,10,11,12,14,17,18,20,34,36,40,46,57],[0,8,13,15,16,32,33,37,39,41,49,62])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,16,32,128,512,1024,2048,4096,16384,131072,262144,1048576,17179869184,68719476736,1099511627776,70368744177664,144115188075855872]
def stop_QM : List Nat := [1,256,8192,32768,65536,4294967296,8589934592,137438953472,549755813888,2199023255552,562949953421312,4611686018427387904]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 2 2 4095 18 12 4096 (ofL [281543712968705,281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,68719476735]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[1,0]]
def stop_d_10 : List (List Nat) := [[w0,w2,w4,w10,w168,w390]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 41 [6438814146953217,1224996759821750273,17452552379439328]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17342142444237594881
def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 11]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 33) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127604__k13

theorem PEqualNP.Outside.V_meta_127604__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17342142444237594881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17342142444237594881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127604__k13.upper, PEqualNP.Outside.V_meta_127604__k13.lower⟩
