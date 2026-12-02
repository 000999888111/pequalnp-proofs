import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127434__k13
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
def w6 : Nat := 9982943851654580874
def w7 : Nat := 723401728380766730
def w8 : Nat := 18374966859414961920
def w9 : Nat := 18374967890207113200
def w10 : Nat := 18446462603027742720
def w11 : Nat := 14974412466062085324
def w12 : Nat := 18379188984066604800
def w13 : Nat := 17361376567555522560
def w14 : Nat := 18446727516610621680
def w15 : Nat := 264913582878960
def w16 : Nat := 1085086035472220160
def w17 : Nat := 3472328296227680304
def w18 : Nat := 11574427654092267680
def w19 : Nat := 17940362863843014904
def w20 : Nat := 14178673876263027908
def w21 : Nat := 4919131752989213764
def w22 : Nat := 18085043209519168250
def w23 : Nat := 3684563667122271010
def w24 : Nat := 11596945995831746800
def w25 : Nat := 18422818335611355050
def w26 : Nat := 6124988953138320640
def w27 : Nat := 3674993371882992384
def w28 : Nat := 10127624197330734220
def w29 : Nat := 12374673150644562858
def w30 : Nat := 18216212550151634124
def w31 : Nat := 17063273453090303180
def w32 : Nat := 18446742978492890880
def w33 : Nat := 18288271243717967308
def w34 : Nat := 18446473641093696010
def w35 : Nat := 18446650250148948650
def w36 : Nat := 18446731983376610560
def w37 : Nat := 18446741655642963404
def w38 : Nat := 18446743708637331370
def w39 : Nat := 18446556061516125440
def w40 : Nat := 18216213649663262156
def w41 : Nat := 18446479095702163200
def w42 : Nat := 1152656522572926720
def w43 : Nat := 12369888076039367594
def w44 : Nat := 18446465901562626816
def w45 : Nat := 6148914326164296960
def w46 : Nat := 230531304514585344
def w47 : Nat := 15987178124200500684
def w48 : Nat := 17294086455919964160
def w49 : Nat := 11529390970613309440
def w50 : Nat := 6872316011595390720
def w51 : Nat := 17654379923751630080
def w52 : Nat := 17723341293061797120
def w53 : Nat := 17316604797659443280
def w54 : Nat := 15982393049595305420
def w55 : Nat := 1152651755159227050
def w56 : Nat := 17365775344212091050
def w57 : Nat := 17294091953478104320
def w58 : Nat := 1080880403494997760
def w59 : Nat := 768438411859724970
def w60 : Nat := 18446726485818470400
def w61 : Nat := 216176080698999552
def w62 : Nat := 18446740556131335372
def w63 : Nat := 18446639212082995360
def w64 : Nat := 6845575888801652480
def w65 : Nat := 18377781652132396810
def w66 : Nat := 720586935663331840
def w67 : Nat := 18446649520004508160
def w68 : Nat := 12249977906276641280
def w69 : Nat := 17339123139398922400
def w70 : Nat := 1083695196212432650
def w71 : Nat := 17364456273855836410
def w72 : Nat := 18446463333172183210
def w73 : Nat := 47851476196393130
def w74 : Nat := 17721934948970067440
def w75 : Nat := 17361553176610775200
def w76 : Nat := 1085097073538173450
def w77 : Nat := 71776849222369450
def w78 : Nat := 67555025218437360
def w79 : Nat := 11577242446809702570
def w80 : Nat := 17361640450346250240
def w81 : Nat := 1085102528146640640
def w82 : Nat := 5787213827046133840
def w83 : Nat := 18442521884633399280
def w84 : Nat := 18403677745132797798
def w85 : Nat := 18446575191300466278
def w86 : Nat := 18394107449893519172
def w87 : Nat := 18446537661876225092
def w88 : Nat := 7378697629483820646
def w89 : Nat := 18384537154654240546
def w90 : Nat := 18446500132451983906
def w91 : Nat := 2459565876494606882
def w92 : Nat := 18446743124521778978
def w93 : Nat := 12288259087233755784
def w94 : Nat := 18432388630850633676
def w95 : Nat := 1012762419733073422
def w96 : Nat := 1148435428713435120
def w97 : Nat := 12320347724212513530
def w98 : Nat := 14770906264011328764
def w99 : Nat := 14703351238792891404
def w100 : Nat := 17221464803810143998
def w101 : Nat := 4630896978723881028
def w102 : Nat := 12658122850304700330
def w103 : Nat := 14757382013288497344
def w104 : Nat := 18389322289388977968
def w105 : Nat := 18446687779573189836
def w106 : Nat := 6148914669761680720
def w107 : Nat := 3689358749001268284
def w108 : Nat := 14738254668489084040
def w109 : Nat := 17578380520380888050
def w110 : Nat := 3689345503322124336
def w111 : Nat := 3689305766284692492
def w112 : Nat := 18446744009285042160
def w113 : Nat := 71777149870080240
def w114 : Nat := 12297833797699415726
def w115 : Nat := 18374966910954569484
def w116 : Nat := 13245679143948
def w117 : Nat := 14699976786066853632
def w118 : Nat := 14757395207428033728
def w119 : Nat := 3689348801857008432
def w120 : Nat := 281251638476748
def w121 : Nat := 18432372086636605632
def w122 : Nat := 225176545447116
def w123 : Nat := 18446463479201071308
def w124 : Nat := 57421771435671756
def w125 : Nat := 18389305796714557488
def w126 : Nat := 18446743854666219468
def w127 : Nat := 71776995251257548
def w128 : Nat := 18446740762289765628
def w129 : Nat := 14771750688941657340
def w130 : Nat := 14699973539071577100
def w131 : Nat := 17578661986767729648
def w132 : Nat := 18374967735588290508
def w133 : Nat := 876173328588
def w134 : Nat := 14757394382794312704
def w135 : Nat := 3689348595698578176
def w136 : Nat := 13892690936171643084
def w137 : Nat := 12297829339523361440
def w138 : Nat := 2459580170145771298
def w139 : Nat := 12297818387356754090
def w140 : Nat := 12297818344407081120
def w141 : Nat := 18374950366740541440
def w142 : Nat := 2459808868564401954
def w143 : Nat := 187647121205930
def w144 : Nat := 18398876083363901520
def w145 : Nat := 2459563677471350818
def w146 : Nat := 47862471312673450
def w147 : Nat := 71793642544500720
def w148 : Nat := 9838300889373780616
def w149 : Nat := 12297642465496268970
def w150 : Nat := 12295014589755599520
def w151 : Nat := 281406257299440
def w152 : Nat := 16492674420480
def w153 : Nat := 280375465148160
def w154 : Nat := 17361657973812822000
def w155 : Nat := 2814792717434890
def w156 : Nat := 18446462645977415690
def w157 : Nat := 42949672970
def w158 : Nat := 11038065953290
def w159 : Nat := 18374966902364634890
def w160 : Nat := 723390733264486410
def w161 : Nat := 18446738511726902000
def w162 : Nat := 275908699159280
def w163 : Nat := 17361652476254681840
def w164 : Nat := 6196760605450260720
def w165 : Nat := 730144440490
def w166 : Nat := 18446727559560294650
def w167 : Nat := 264956532551930
def w168 : Nat := 3689292666634436642
def w169 : Nat := 1085086078421893130
def w170 : Nat := 17361641524088074490
def w171 : Nat := 17361640793943634000
def w172 : Nat := 47851433246720160
def w173 : Nat := 14757451334060670924
def w174 : Nat := 17361652519204354810
def w175 : Nat := 67555068168110330
def w176 : Nat := 1080880446444670730
def w177 : Nat := 18374967589559402410
def w178 : Nat := 18442510889517118960
def w179 : Nat := 187604171532960
def w180 : Nat := 176652004925610
def w181 : Nat := 18446650207199275680
def w182 : Nat := 12297641778301501450
def w183 : Nat := 18446639255032668330
def w184 : Nat := 18422818292661682080
def w185 : Nat := 12297828652328593920
def w186 : Nat := 12249977949226314250
def w187 : Nat := 18085043166569495280
def w188 : Nat := 11574427697041940650
def w189 : Nat := 2459528493099253794
def w190 : Nat := 18085032214402887930
def w191 : Nat := 11574438649208548000
def w192 : Nat := 18082228416801733360
def w193 : Nat := 186916976765440
def w194 : Nat := 18374779942438196480
def w195 : Nat := 12249791719444316330
def w196 : Nat := 18229723555195321596
def w197 : Nat := 18158514784117457148
def w198 : Nat := 71209853409623292
def w199 : Nat := 12153149036796881064
def w200 : Nat := 18229538253126259828
def w201 : Nat := 12144234557294050556
def w202 : Nat := 18374686483949813760
def w203 : Nat := 18229446478265057532
def w204 : Nat := 18158791861047721212
def w205 : Nat := 72056494543077120
def w206 : Nat := 12249978636421081770
def w207 : Nat := 12288221703838402696
def w208 : Nat := 18432332555757604044
def w209 : Nat := 12297829236444146312
def w210 : Nat := 72057370716405708
def w211 : Nat := 3530821215327354672
def w212 : Nat := 3472555895134682928
def w213 : Nat := 12105861240698480808
def w214 : Nat := 12249978627831147176
def w215 : Nat := 6076759236351949908
def w216 : Nat := 18374967941746720764
def w217 : Nat := 1082331758844
def w218 : Nat := 278159262022908
def w219 : Nat := 71776119077928960
def w220 : Nat := 12249940522881288192
def w221 : Nat := 12297791853048793224
def w222 : Nat := 18446650104120060552
def w223 : Nat := 187501092317832
def w224 : Nat := 6125026336533673728
def w225 : Nat := 18229445602091728944
def w226 : Nat := 18158513701785698304
def w227 : Nat := 12250541586374634154
def w228 : Nat := 12105863448311671466
def w229 : Nat := 18158790778715962368
def w230 : Nat := 18374689782484697856
def w231 : Nat := 14771750482783227084
def w232 : Nat := 18230567980125650172
def w233 : Nat := 2449995727284216354
def w234 : Nat := 18229726853730205692
def w235 : Nat := 3530593616420352048
def w236 : Nat := 72057525335228400
def w237 : Nat := 3458817497342423088
def w238 : Nat := 17365863605790044400
def w239 : Nat := 3472331594762564400
def w240 : Nat := 18216212756310064380
def w241 : Nat := 12297922840961417130
def w242 : Nat := 12321754755499010730
def w243 : Nat := 18229445395933298688
def w244 : Nat := 18445898553562562304
def w245 : Nat := 277076930264064
def w246 : Nat := 216453157629263616
def w247 : Nat := 18229722472863562752
def w248 : Nat := 18442505391958978800
def w249 : Nat := 14699974363705298124
def w250 : Nat := 17294087486712115440
def w251 : Nat := 17207390986251857646
def w252 : Nat := 18082228459751406330
def w253 : Nat := 720586978613004810
def w254 : Nat := 3472275519669534768
def w255 : Nat := 18229670778637176060
def w256 : Nat := 18374910784321932288
def w257 : Nat := 18389322083230547712
def w258 : Nat := 14700029562624999168
def w259 : Nat := 17294102948594384640
def w260 : Nat := 14757170958595522764
def w261 : Nat := 17361377598347673840
def w262 : Nat := 17361447211177623616
def w263 : Nat := 1085090450698601476
def w264 : Nat := 14954993707731570570
def w265 : Nat := 14757448241684217084
def w266 : Nat := 18446674533894045888
def w267 : Nat := 12297847043378559674
def w268 : Nat := 1085139018188795952
def w269 : Nat := 17361588498421825728
def w270 : Nat := 14757236310817913916
def w271 : Nat := 18446731931837002996
def w272 : Nat := 194269960777904
def w273 : Nat := 8391460049216894068
def w274 : Nat := 13889313184910721216
def w275 : Nat := 15914838024376868060
def w276 : Nat := 18446550907555369040
def w277 : Nat := 868082074056920076
def w278 : Nat := 14757240726044295232
def w279 : Nat := 18446705440478715100
def w280 : Nat := 154532923346060
def w281 : Nat := 3689310181511073808
def w282 : Nat := 6076574518398440532
def w283 : Nat := 8444378152304670000
def w284 : Nat := 18446720893771049706
def w285 : Nat := 6148891511298015296
def w286 : Nat := 52982716575792
def w287 : Nat := 4340410370284600380
def w288 : Nat := 18446555322781750356
def w289 : Nat := 18446475848706886668
def w290 : Nat := 18388477864458649392
def w291 : Nat := 18446515585744318512
def w292 : Nat := 6129492621486216464
def w293 : Nat := 14916149568230969088
def w294 : Nat := 17269879238550024106
def w295 : Nat := 3472553472773127420
def w296 : Nat := 1085099281151364108
def w297 : Nat := 211930866303168
def w298 : Nat := 14757183328101338124
def w299 : Nat := 16204198715729174752
def w300 : Nat := 17651002172490708212
def w301 : Nat := 12731870419501494448
def w302 : Nat := 3617008641903833650
def w303 : Nat := 13455272147882261178
def w304 : Nat := 17361654726817545468
def w305 : Nat := 17361429550272098352
def w306 : Nat := 14757395259540303598
def w307 : Nat := 18085043205577904144
def w308 : Nat := 18446744072850558156
def w309 : Nat := 18070969245935270650
def w310 : Nat := 18446462601596108800
def w311 : Nat := 18446744069414584320
def w312 : Nat := 14355446864211694
def w313 : Nat := 4008636142
def w314 : Nat := 18374966859430559726
def w315 : Nat := 18374966855421923584
def w316 : Nat := 14757170082422194176
def w317 : Nat := 3689292520605548544
def w318 : Nat := 3689348813882916864
def w319 : Nat := 18085043209503832592
def w320 : Nat := 18432388626559008768
def w321 : Nat := 18446744072277895850
def w322 : Nat := 3689348814455579170
def w323 : Nat := 18446744073706209228
def w324 : Nat := 71777214291247308
def w325 : Nat := 18070969245933042392
def w326 : Nat := 71777214277877760
def w327 : Nat := 4291624908
def w328 : Nat := 14771750701823216844
def w329 : Nat := 18085043205308416000
def w330 : Nat := 18389040823002136370
def w331 : Nat := 18446744069417861170
def w332 : Nat := 18432670105830686720
def w333 : Nat := 14073963587174450
def w334 : Nat := 3617008644497657036
def w335 : Nat := 18446744070256734770
def w336 : Nat := 12297641735351828480
def w337 : Nat := 71777214281154610
def w338 : Nat := 18374966859418238770
def w339 : Nat := 14757395259809791742
def w340 : Nat := 18085043208677017800
def w341 : Nat := 572662306
def w342 : Nat := 12249977906278869538
def w343 : Nat := 2863311530
def w344 : Nat := 18376092776515043276
def w345 : Nat := 18446744069427953868
def w346 : Nat := 18374966859428331468
def w347 : Nat := 18446744073423220462
def w348 : Nat := 13527612320434006698
def w349 : Nat := 14757170083281174528
def w350 : Nat := 14468034568457485050
def w351 : Nat := 3689569575201995514
def w352 : Nat := 18084767257870336000
def w353 : Nat := 18014673391586572850
def w354 : Nat := 3617008645272435450
def w355 : Nat := 18374966859431346170
def w356 : Nat := 3978709508603825356
def w357 : Nat := 18070969241724518400
def w358 : Nat := 70369817935872250
def w359 : Nat := 18028747355170470450
def w360 : Nat := 14757395255599039492
def w361 : Nat := 18374966855220593920
def w362 : Nat := 18432388626643158276
def w363 : Nat := 4210752250
def w364 : Nat := 18070969245931993800
def w365 : Nat := 18084822448200089600
def w366 : Nat := 3617229402380761850
def w367 : Nat := 18389322302270537472
def w368 : Nat := 18014673391599680250
def w369 : Nat := 18085043205311692850
def w370 : Nat := 18446744073692839680
def w371 : Nat := 3906369335782591692
def w372 : Nat := 12249977906287782570
def w373 : Nat := 3689348814738567936
def w374 : Nat := 18085043206150566450
def w375 : Nat := 14757395256441189942
def w376 : Nat := 18374966856062744370
def w377 : Nat := 18374966858589195720
def w378 : Nat := 18085043209502784000
def w379 : Nat := 18389322297992282112
def w380 : Nat := 18432388630853910526
def w381 : Nat := 57421771422564356
def w382 : Nat := 18374966855995634482
def w383 : Nat := 15597806
def w384 : Nat := 14355442855575552
def w385 : Nat := 18446518897164091392
def w386 : Nat := 14355442857803810
def w387 : Nat := 18389040818720604160
def w388 : Nat := 4281532210
def w389 : Nat := 14073963583897600
def w390 : Nat := 3276850
def w391 : Nat := 3435973836
def w392 : Nat := 3617008641061683200
def w393 : Nat := 18374403900029324492
def w394 : Nat := 18389040822998859520
def w395 : Nat := 18446517793357496320
def w396 : Nat := 14829509152295813120
def w397 : Nat := 842150450
def w398 : Nat := 18374966858576088320
def w399 : Nat := 14829735428352901120
def w400 : Nat := 18432670110108942080
def w401 : Nat := 289360694720908492
def w402 : Nat := 3617008641900556800
def w403 : Nat := 3602934678319936050
def w404 : Nat := 275951648832250
def w405 : Nat := 14757395255531667456
def w406 : Nat := 14468034564246732800
def w407 : Nat := 18445336677347557320
def w408 : Nat := 70369817932595400
def w409 : Nat := 18431262713766936570
def w410 : Nat := 56295854351974650
def w411 : Nat := 14467813807138406400
def w412 : Nat := 220761319078650
def w413 : Nat := 18157162621021323264
def w414 : Nat := 18446462594434531276
def w415 : Nat := 71495735019569356
def w416 : Nat := 70369817919488000
def w417 : Nat := 361419389126115276
def w418 : Nat := 18086169122408497356
def w419 : Nat := 18028747350972825600
def w420 : Nat := 16384250
def w421 : Nat := 18445336677334449920
def w422 : Nat := 3689067335466889984
def w423 : Nat := 14771469222551538892
def w424 : Nat := 18374966859428069320
def w425 : Nat := 3368601800
def w426 : Nat := 57421771438948606
def w427 : Nat := 14757170083264331776
def w428 : Nat := 225176545459966
def w429 : Nat := 3674993371886269234
def w430 : Nat := 14699973487545076936
def w431 : Nat := 14757395258970918142
def w432 : Nat := 4207475400
def w433 : Nat := 57421775633316606
def w434 : Nat := 4197644850
def w435 : Nat := 18389322302272765730
def w436 : Nat := 71777214293475566
def w437 : Nat := 52636623814918314
def w438 : Nat := 15987178196928613580
def w439 : Nat := 18398892597512044356
def w440 : Nat := 6148914690950186052
def w441 : Nat := 1229782937960972288
def w442 : Nat := 17578661999602102512
def w443 : Nat := 217020518463700992
def w444 : Nat := 17216961131453612032
def w445 : Nat := 6148914689804861440

def s0_T : Nat := 9114861777597660798
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1],[0,1],[0],[1,0],[0,1,0]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32,64]
def s0_QM : List Nat := [1,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 6 2 4 1365 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,4,8,1,5,3,2,17,6,7,11,14]]
def s0_d_2 : List (List Nat) := [[w0,w1,w2],[w3,w4,w5],[w6,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w0,w3,w4,w2],[w3,w4,w1,w2],[w7,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 4 [8448]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
def s0_x_3 := toC16 s0_d_3
theorem s0_n_3 : 3 = s0_d_3.length := rfl
def s0_d_4 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 3) (nx := s0_x_3) (decHints s0_P 12 [205163978892336]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 8610450922633328510
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[1,2,3,4,8,13,14],[0,7,11,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,256,8192,16384]
def s1_QM : List Nat := [1,128,2048,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 15 7 4 16 17895697 268435455 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [49120]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 3986872404974778196
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[2,4,6,8,10,13],[0,3,5,11,14,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,16,64,256,1024,8192]
def s2_QM : List Nat := [1,8,32,2048,16384,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 63 6 6 64 1090785345 68719476735 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [36832]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 18407618454937206644
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[2,4,5,8,9,11],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16,32,256,512,2048]
def s3_QM : List Nat := [1,2,8,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 6 4 16 1118481 16777215 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 8391460049216894068
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[2,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [4,16,32,64]
def s4_QM : List Nat := [1,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 3 4 2 4 85 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 8607636129915893620
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,4,5,8,9],[0,1,3,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,16,32,256,512]
def s5_QM : List Nat := [1,2,8,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 15 5 4 16 69905 1048575 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 15625477333024561368
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [8,16,128]
def s6_QM : List Nat := [2,4,32]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 7 3 3 8 73 511 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 1098728174457419636
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (23925738098196565,5,[1,2,4],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (6148914691236517205,6,[2,4,1,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (14699973487531969536,3,[4,2,0],true) := mkSlice (w := 10) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(23925738098196565,5,[1,2,4],false),(12297829382473034410,6,[1,2,3,4],false),(2459565876494606882,5,[2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false),(6148914691236517205,6,[2,4,1,3],false),(14699973487531969536,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_6
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,1,2)]),(1,[(2,1,3),(1,4,2)]),(2,[(2,0,2),(1,3,1)]),(3,[]),(4,[(1,2,3)]),(5,[(3,0,1),(1,4,2)]),(2,[(3,0,2)]),(4,[]),(6,[]),(0,[(3,1,2)]),(5,[(0,0,1)]),(1,[(0,1,3)]),(5,[]),(1,[]),(2,[]),(2,[(0,0,2)]),(0,[]),(0,[(0,1,2)]),(1,[(3,1,3)]),(5,[(1,0,1)]),(1,[(1,1,3)]),(2,[(1,0,2)]),(0,[(1,1,2)]),(2,[(2,0,2)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,4,5,6,8,9,13,14,16,19,21,25,26,27],[0,1,3,11,15,22,23,29,30])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,16,32,64,256,512,8192,16384,65536,524288,2097152,33554432,67108864,134217728]
def s7_QM : List Nat := [1,2,8,2048,32768,4194304,8388608,536870912,1073741824]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 24 24 511 14 9 512 (ofL [18049651735527937,144397213884223496]) (ofL [1152921504606846975,1152921504606846975,63]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[13,3,14,7,16,12,6,15,23,8,10,18,0,9,19,21],[11,1,2,17,20,22,24,25,26,4,5,27]]
def s7_d_5 : List (List Nat) := [[w3,w4,w2,w9,w10],[w3,w11,w2,w8,w10],[w3,w4,w2,w12,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 20 [13740899706755312411,2695148544275311]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
theorem s7_n_5 : 3 = s7_d_5.length := rfl
def s7_d_6 : List (List Nat) := [[w3,w4,w13,w2,w8,w10],[w3,w4,w2,w8,w10,w14],[w15,w3,w4,w2,w8,w10],[w16,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := levelStep_fast (nl := 3) (nx := s7_x_5) (decHints s7_P 127 [3052039378796828090,12732029687901120295,377066084828786968,3544697002699475717,2666220154545455883,1459478204242334232,816014754437433403,3612798079307427840,13159874575664362555,221541365369417904]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 4 = s7_d_6.length := rfl
def s7_d_7 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 4) (nx := s7_x_6) (decHints s7_P 16 [13524842661208252496,507563452]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 10416984888683040912
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[],[0]],[4,7],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [16,128]
def s8_QM : List Nat := [1,8,32,64]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 2 4 16 17 255 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,3,2,1]]
def s8_d_1 : List (List Nat) := [[w17,w18]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w18,w4,w2],[w17,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 2 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 2) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1 : List (List Nat) := [[w4,w19],[w20,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w4,w2],[w21,w4,w2],[w4,w2,w22],[w7,w4,w2]]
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

def s10_T : Nat := 17028370023394110544
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,3,0],true) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (6148914691236517205,3,[3,1,2],false) := mkSlice (w := 0) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(17361641481138401520,4,[1,3,0],true),(6148914691236517205,3,[3,1,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(3,0,1)]),(2,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,6,10,11,13,14,15],[0,2,3,5,7,9,12])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,64,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,8,32,128,512,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 127 7 7 128 4432676798593 562949953421311 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,4,5,2,3,6]]
def s10_d_3 : List (List Nat) := [[w23,w3,w2,w8],[w24,w3,w4,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 2 = s10_d_3.length := rfl
def s10_d_4 : List (List Nat) := [[w3,w4,w2,w8,w25],[w26,w3,w4,w2,w8],[w27,w3,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 8 [1140863264]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 13 [16241915625020985824,1]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 9222386859403673596
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[2,3,4,5,7,8,9,11,13,14],[0,1,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128,256,512,2048,8192,16384]
def s11_QM : List Nat := [1,2,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 10 3 8 153391689 1073741823 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [53216]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 8970181431921507452
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := fun _ h => by cases h
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[1],[]],[2,3,4,5,6],[0,1,7])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide +kernel)
def s12_PM : List Nat := [4,8,16,32,64]
def s12_QM : List Nat := [1,2,128]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 7 5 3 8 4681 32767 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,2,3,1]]
def s12_d_1 : List (List Nat) := [[w28,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_1 : LevelN true s12_T 1 s12_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 0) rfl rfl (by decide +kernel)
def s12_x_1 := toC16 s12_d_1
theorem s12_n_1 : 1 = s12_d_1.length := rfl
def s12_d_2 : List (List Nat) := [[w0,w4,w2],[w21,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 1) (nx := s12_x_1) (decHints s12_P 1 [0]) s12_cfg s12_l_1 s12_n_1 rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 4 [12321]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 6302602300594018150
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (56294136361779,4,[2,0,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
def s13_Z : List SliceD := [(56294136361779,4,[2,0,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1),(3,3,2)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(0,0,1)]),(0,[]),(0,[(3,0,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,5,6,8,9,10,12,16,17,18,20,21,25,26,28],[0,4,7,13,15,19,27,29])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,32,64,256,512,1024,4096,65536,131072,262144,1048576,2097152,33554432,67108864,268435456]
def s13_QM : List Nat := [1,16,128,8192,32768,524288,134217728,536870912]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 255 16 8 256 (ofL [72340172838076673,4521260802379792,1]) (ofL [1152921504606846975,1152921504606846975,255]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[4,1,0,5,2,3,7,12,8,16,20,6,10,13,19,21],[29,9,11,14,15,22,23,17,18,25,31,33,38,39,46,24],[26,30,32,34,37,40,27,28,35,36,41,47,52,53,54,58],[42,43,44,45,48,49,50,51,55,56,57,59,60,61]]
def s13_d_1 : List (List Nat) := [[w29,w30]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2 : List (List Nat) := [[w3,w31,w32],[w3,w33,w34],[w3,w33,w32],[w3,w33,w35],[w3,w33,w36],[w3,w33,w37],[w3,w30,w38],[w3,w30,w39],[w3,w40,w35],[w3,w30,w41],[w42,w3,w30],[w43,w30,w10],[w3,w30,w44],[w45,w3,w30],[w46,w3,w30],[w3,w47,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 3 [8370]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 16 = s13_d_2.length := rfl
def s13_d_3_0 : List (List Nat) := [[w3,w31,w8,w10],[w49,w3,w4,w32],[w50,w3,w4,w8],[w3,w2,w33,w10],[w3,w4,w51,w34],[w7,w3,w33,w10],[w3,w33,w8,w10],[w3,w4,w51,w32],[w3,w4,w51,w35],[w3,w51,w33,w10],[w3,w33,w10],[w3,w4,w51,w36],[w3,w4,w52,w8],[w3,w30,w25,w10],[w3,w4,w48,w38],[w3,w4,w53,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_0 : LevelN true s13_T 3 s13_d_3_0 := levelStep_fast (nl := 16) (nx := s13_x_2) (decHints s13_P 18 [12833969771400006411,31972293414]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_1 : List (List Nat) := [[w3,w54,w48,w10],[w3,w4,w48,w39],[w26,w3,w30,w10],[w3,w30,w8,w35],[w55,w3,w4,w8],[w3,w4,w56,w8],[w3,w4,w57,w35],[w58,w3,w30,w10],[w3,w2,w30,w32],[w3,w4,w48,w41],[w59,w3,w4,w32],[w3,w30,w8,w60],[w3,w48,w30,w32],[w61,w3,w30,w10],[w3,w30,w8,w62],[w3,w30,w8,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_1 : LevelN true s13_T 3 s13_d_3_1 := levelStep_fast (nl := 16) (nx := s13_x_2) (decHints s13_P 14 [10460095812542866098,121803]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3_2 : List (List Nat) := [[w3,w30,w32],[w45,w3,w4,w48],[w42,w3,w4,w48],[w3,w47,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3_2 : LevelN true s13_T 3 s13_d_3_2 := levelStep_fast (nl := 16) (nx := s13_x_2) (decHints s13_P 9 [1329563577226167]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_d_3 : List (List Nat) := (s13_d_3_0 ++ (s13_d_3_1 ++ s13_d_3_2))
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := (LevelN_append s13_l_3_0 (LevelN_append s13_l_3_1 s13_l_3_2))
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 36 = s13_d_3.length := rfl
def s13_d_4_0 : List (List Nat) := [[w3,w4,w2,w8,w63],[w7,w18,w4,w8,w10],[w49,w3,w4,w8,w10],[w64,w3,w4,w8,w10],[w18,w3,w4,w8,w63],[w18,w3,w4,w8,w35],[w18,w3,w4,w8,w32],[w3,w4,w2,w65,w10],[w3,w4,w2,w51,w10],[w3,w4,w2,w8,w34],[w66,w3,w4,w8,w10],[w7,w3,w4,w65,w10],[w7,w3,w4,w51,w10],[w3,w4,w51,w8,w10],[w3,w4,w51,w10],[w7,w3,w4,w8,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 24 [8624986071014721035,3220604358293500459,27]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1 : List (List Nat) := [[w7,w3,w4,w8,w35],[w7,w3,w4,w8,w32],[w3,w4,w2,w8,w67],[w68,w3,w4,w2,w32],[w3,w4,w48,w25,w10],[w3,w4,w69,w8,w10],[w70,w3,w4,w8,w10],[w3,w4,w2,w8,w38],[w3,w4,w71,w8,w10],[w3,w4,w53,w8,w10],[w3,w4,w2,w8,w72],[w73,w3,w4,w2,w32],[w3,w54,w2,w8,w10],[w3,w4,w74,w8,w10],[w24,w3,w4,w8,w10],[w3,w4,w2,w8,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 14 [5425617348318115211,12266160]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_2 : List (List Nat) := [[w26,w3,w4,w48,w10],[w3,w4,w48,w8,w35],[w58,w3,w4,w8,w35],[w3,w4,w75,w8,w35],[w76,w3,w4,w8,w35],[w77,w3,w4,w2,w8],[w3,w2,w30,w8,w10],[w3,w4,w2,w8,w60],[w58,w3,w4,w48,w10],[w3,w4,w48,w2,w32],[w59,w3,w4,w8,w10],[w3,w48,w30,w8,w10],[w3,w30,w8,w10],[w3,w4,w48,w8,w60],[w3,w4,w48,w8,w32],[w3,w4,w48,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_2 : LevelN true s13_T 4 s13_d_4_2 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 48 [14752848786573996715,14247069716865313883,17067536390121294864,14283659950753061313,264619539839397031]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_3 : List (List Nat) := [[w78,w3,w4,w2,w32],[w3,w4,w2,w8,w41],[w79,w3,w4,w8,w10],[w58,w3,w4,w8,w41],[w58,w3,w4,w8,w32],[w45,w3,w4,w2,w8],[w3,w4,w80,w8,w32],[w81,w3,w4,w8,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4_3 : LevelN true s13_T 4 s13_d_4_3 := levelStep_fast (nl := 36) (nx := s13_x_3) (decHints s13_P 10 [4833520780296113]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := ((s13_d_4_0 ++ s13_d_4_1) ++ (s13_d_4_2 ++ s13_d_4_3))
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append (LevelN_append s13_l_4_0 s13_l_4_1) (LevelN_append s13_l_4_2 s13_l_4_3))
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 56 = s13_d_4.length := rfl
def s13_d_5_0 : List (List Nat) := [[w18,w3,w4,w2,w8,w10],[w18,w3,w4,w8,w10],[w3,w4,w2,w22,w8,w10],[w7,w3,w4,w2,w8,w10],[w7,w3,w4,w8,w10],[w82,w3,w4,w2,w8,w10],[w68,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w25,w10],[w73,w3,w4,w2,w8,w10],[w26,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w35],[w3,w4,w48,w2,w8,w10],[w3,w4,w48,w8,w10],[w3,w4,w2,w8,w83,w10],[w78,w3,w4,w2,w8,w10],[w58,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 56) (nx := s13_x_4) (decHints s13_P 103 [8886084442599612427,6224145707054756581,5383010621249599812,14253523713693891374,13889238670101560523,772281301941935112,9037980486431681630,13962788149504248016,2077070090600894738,4327347712397857053]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := [[w58,w3,w4,w8,w10],[w3,w4,w2,w8,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 56) (nx := s13_x_4) (decHints s13_P 30 [3331190366119608025,4322235703325517,17370187212936514878,32]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 18 = s13_d_5.length := rfl
def s13_d_6 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 18) (nx := s13_x_5) (decHints s13_P 29 [3132167464194978272,15837756904186092427,205875141982779]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 9186920471163993982
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (71777214294589695,5,[0,1,2],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(71777214294589695,5,[0,1,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,2,4,8,11,13,14],[0,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,16,256,2048,8192,16384]
def s14_QM : List Nat := [1,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 3 7 2 4 5461 16383 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [53216]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 8610732878646441966
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (67555025218437360,5,[0,1,4],false) := mkSlice (w := 4) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s15_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (16557098929935,5,[0,1,3],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(67555025218437360,5,[0,1,4],false),(17361641481138401520,6,[0,1,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(71777214294589695,6,[2,0,1,4],false),(16557098929935,5,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,1),(1,3,2)]),(1,[]),(2,[(1,0,1),(0,0,1)]),(1,[(1,0,1),(0,0,1)]),(3,[(0,1,2),(1,1,2)]),(4,[(0,0,1),(1,0,1)]),(1,[(2,0,1),(1,4,2)]),(2,[(2,0,1),(1,4,2)]),(3,[]),(4,[(2,0,1),(1,3,2)]),(4,[(2,0,1)]),(4,[]),(3,[(2,1,2)]),(3,[(3,1,2)]),(2,[(0,0,1)]),(2,[]),(1,[(0,0,1)]),(3,[(0,1,2)]),(4,[(0,0,1)]),(2,[(1,0,1)]),(1,[(1,0,1)]),(3,[(1,1,2)]),(4,[(1,0,1)]),(1,[(2,0,1)]),(2,[(2,0,1)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[],[0]],[1,2,3,5,6,7,12,13,14,16,19,20,21,22,25,26],[0,4,15,23,27])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,4096,8192,16384,65536,524288,1048576,2097152,4194304,33554432,67108864]
def s15_QM : List Nat := [1,16,32768,8388608,134217728]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 25 25 31 16 5 32 (ofL [37191016277640225,33825]) (ofL [1152921504606846975,1048575]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[1,8,11,15,12,10,0,17,2,25,14,18,19,34,35,27],[3,28,6,7,16,20,26,4,30,21,23,24,29,5,9,32],[42,31,33,13,37,22,40]]
def s15_d_3 : List (List Nat) := [[w0,w2,w84,w10],[w0,w2,w8,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 2 = s15_d_3.length := rfl
def s15_d_4 : List (List Nat) := [[w0,w3,w2,w86,w10],[w0,w3,w2,w8,w87],[w88,w3,w2,w8,w10],[w88,w0,w2,w8,w10],[w88,w1,w2,w8,w10],[w3,w4,w2,w89,w90],[w91,w3,w2,w86,w10],[w3,w4,w2,w89,w92],[w91,w3,w2,w8,w87]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 3 [27577]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 9 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w91,w0,w4,w2,w8,w10],[w0,w3,w1,w2,w8,w10],[w0,w1,w2,w8,w10],[w91,w3,w1,w2,w8,w10],[w91,w3,w4,w2,w89,w10],[w3,w4,w2,w89,w10],[w91,w3,w4,w2,w8,w90],[w3,w4,w2,w8,w90],[w91,w21,w3,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 9) (nx := s15_x_4) (decHints s15_P 64 [9351361479422192512,9633976737494055003,1781088648993486264,8902344928515538139,6213626410075655035,7302135331841320667,2087471974]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 9 = s15_d_5.length := rfl
def s15_d_6 : List (List Nat) := [[w0,w3,w4,w2,w8,w10],[w3,w4,w1,w2,w8,w10],[w91,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 9) (nx := s15_x_5) (decHints s15_P 124 [1369264724890102601,10715114311808393591,8618658992756472363,4304165379348564747,13018529507032460107,1369282316928201142,12806744945073449963,18100449290022206129,1463023486639325184,8965420172244773921,4923917612644764764,4520716]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 3 = s15_d_6.length := rfl
def s15_d_7 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 3) (nx := s15_x_6) (decHints s15_P 30 [2441265471475203001,2162257914891350046,266587877379]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 8 := lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T : Nat := 18419793123856105536
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,16,24),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (14757395258967641292,6,[0,3,2,4],false) := mkSlice (w := 2) s16_B s10_B s10_L (by decide +kernel)
def s16_Z : List SliceD := [(14757395258967641292,6,[0,3,2,4],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[6,14,21,23,25,27,30],[2,4,5,7,10,11,12,15,17,19,20,22])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [64,16384,2097152,8388608,33554432,134217728,1073741824]
def s16_QM : List Nat := [4,16,32,128,1024,2048,4096,32768,131072,524288,1048576,4194304]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 4095 7 12 4096 (ofL [281543712968705,4097]) (ofL [1152921504606846975,16777215]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_6 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [135136]) s16_cfg (LevelN_nil true s16_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 7 := lowSearch s16_B s16_l_6 (by decide +kernel)

def s17_T : Nat := 6878227484323897204
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s17_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s17_B s12_B s12_L (by decide +kernel)
def s17_Z : List SliceD := [(71777214294589695,3,[0,1,2],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false)]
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
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(2,[]),(1,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,4,5,6,8,11,12,14],[0,3,7,13,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,16,32,64,256,2048,4096,16384]
def s17_QM : List Nat := [1,8,128,8192,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 4 4 31 8 5 32 35468117025 1099511627775 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,3,0,5,1,4,6]]
def s17_d_3 : List (List Nat) := [[w93,w2,w8,w94],[w3,w2,w94,w83]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 2 = s17_d_3.length := rfl
def s17_d_4 : List (List Nat) := [[w3,w2,w8,w94],[w3,w4,w2,w8,w83],[w78,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 2) (nx := s17_x_3) (decHints s17_P 9 [12887213378]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 3 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 3) (nx := s17_x_4) (decHints s17_P 14 [7142709369256153568,2]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 14033993530586874562
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,64,128]
def s18_QM : List Nat := [1,4,8,16,32]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 3 5 32 1057 32767 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,3,2,1]]
def s18_d_1 : List (List Nat) := [[w95,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_1 : LevelN true s18_T 1 s18_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 0) rfl rfl (by decide +kernel)
def s18_x_1 := toC16 s18_d_1
theorem s18_n_1 : 1 = s18_d_1.length := rfl
def s18_d_2 : List (List Nat) := [[w4,w1,w2],[w7,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 1) (nx := s18_x_1) (decHints s18_P 1 [0]) s18_cfg s18_l_1 s18_n_1 rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 2 = s18_d_2.length := rfl
def s18_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 2) (nx := s18_x_2) (decHints s18_P 4 [12816]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 2302500442861740020
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s19_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (14757395258967641292,4,[0,2,3],true) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],true)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2),(1,1,2)]),(0,[(2,1,2),(1,3,0)]),(1,[]),(0,[(2,1,2),(3,3,0)]),(2,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[],[2]],[2,4,5,6,7,8,9,10,11,12],[0,3,13,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,16,32,64,128,256,512,1024,2048,4096]
def s19_QM : List Nat := [1,8,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 10 10 31 10 5 32 36319351833633 1125899906842623 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0,3,5,10,7,13,6,9,1,11,12,14,15,19,8,20],[22,23,2,4,16,17,18,27]]
def s19_d_3 : List (List Nat) := [[w96,w3,w4,w2],[w96,w3,w4,w48],[w96,w3,w4,w83],[w97,w98,w2,w8],[w97,w99,w2,w8],[w97,w100,w2,w8],[w101,w102,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 7 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w78,w3,w4,w48,w8],[w3,w4,w48,w2,w83],[w3,w4,w48,w83],[w78,w3,w4,w2,w83],[w78,w97,w4,w2,w8],[w97,w4,w2,w8],[w78,w3,w98,w2,w8],[w78,w3,w99,w2,w8],[w78,w58,w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 7) (nx := s19_x_3) (decHints s19_P 21 [12803932754544198528,3473297996630]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 9 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w3,w4,w48,w2,w8],[w3,w4,w2,w8,w83],[w78,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 9) (nx := s19_x_4) (decHints s19_P 64 [4263575281809252454,1303518345717589177,12705880759212854162,12331464569884252992,57345386577486609]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 3 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 3) (nx := s19_x_5) (decHints s19_P 14 [1993179363282131936]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 7 := lowSearch s19_B s19_l_6 (by decide +kernel)

def s20_T : Nat := 17172487410526776912
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,4,[2,0,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[4,6,9,10,13,14],[0,2,5,7,8,12])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [16,64,512,1024,8192,16384]
def s20_QM : List Nat := [1,4,32,128,256,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 17708423943926379968
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := fun _ h => by cases h
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[6,7,10,13,14],[2,4,11])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide +kernel)
def s21_PM : List Nat := [64,128,1024,8192,16384]
def s21_QM : List Nat := [4,16,2048]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := []
def s21_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 3708465100000533852
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,6,[0,2,1,4],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (1085102592571150095,7,[0,3,1,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (361700864190383365,5,[1,3,4],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (18374966859414961920,5,[4,2,0,1],true) := mkSlice (w := 8) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (93823560602965,5,[1,2,3],false) := mkSlice (w := 0) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (6148914691236517205,6,[1,3,2,4],false) := mkSlice (w := 0) s22_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (12297829382473034410,4,[2,1,4],false) := mkSlice (w := 1) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (12249977906276641280,4,[2,1,4],false) := mkSlice (w := 9) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (47851476196393130,4,[2,1,4],false) := mkSlice (w := 1) s22_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (1095216660735,3,[0,2,1],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
def s22_Z : List SliceD := [(71777214294589695,6,[0,2,1,4],false),(1085102592571150095,7,[0,3,1,4],false),(361700864190383365,5,[1,3,4],false),(18374966859414961920,5,[4,2,0,1],true),(93823560602965,5,[1,2,3],false),(6148914691236517205,6,[1,3,2,4],false),(12297829382473034410,4,[2,1,4],false),(12249977906276641280,4,[2,1,4],false),(17361641481138401520,4,[4,3,1,0],true),(47851476196393130,4,[2,1,4],false),(1095216660735,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,4,1)]),(1,[(3,2,3),(1,4,1)]),(1,[(1,1,3),(2,4,0)]),(1,[]),(2,[(3,0,1)]),(3,[(3,1,3)]),(4,[(3,0,2),(1,3,1)]),(5,[]),(3,[]),(6,[]),(1,[(1,0,1)]),(6,[(3,0,1)]),(3,[(1,0,1)]),(0,[(1,2,3),(1,1,3)]),(4,[]),(4,[(0,0,2)]),(4,[(2,0,1)]),(1,[(0,2,3),(1,2,3)]),(4,[(0,0,1)]),(1,[(1,2,3),(3,2,3)]),(4,[(3,0,1)]),(4,[(3,0,2)]),(1,[(1,1,3)]),(1,[(0,1,2),(1,4,3)]),(1,[(2,1,2),(2,4,3)]),(1,[(3,1,3)]),(1,[(1,2,3)]),(0,[(1,1,3)]),(6,[(1,0,2)]),(7,[(1,0,2)]),(8,[]),(4,[(2,0,1),(1,3,2)]),(0,[(1,1,3),(3,2,3)]),(1,[(3,2,3),(3,4,1)]),(9,[(1,0,2)]),(4,[(1,1,2)]),(4,[(2,1,2),(1,3,0)]),(4,[(2,1,2),(3,3,0)]),(10,[]),(1,[(1,0,2),(1,0,1)]),(0,[]),(7,[]),(5,[(0,0,1)]),(2,[(0,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)]),(5,[(3,0,1)]),(4,[(1,0,2)]),(1,[(1,1,2)]),(0,[(2,2,3)]),(4,[(2,0,2)]),(1,[(3,1,2),(1,4,3)]),(1,[(3,1,2)]),(1,[(1,2,3),(2,2,3)]),(0,[(1,2,3)]),(1,[(0,2,3)]),(4,[(1,0,1)]),(1,[(2,2,3)]),(1,[(2,1,3)]),(4,[(2,1,2)]),(1,[(1,1,3),(0,4,2)]),(1,[(1,1,3),(2,4,2)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(3,0,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,3,4,6,8,10,11,12,16,18,21,22,25,28,29],[0,1,5,7,9,13,14,15,19,23,26,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,8,16,64,256,1024,2048,4096,65536,262144,2097152,4194304,33554432,268435456,536870912]
def s22_QM : List Nat := [1,2,32,128,512,8192,16384,32768,524288,8388608,67108864,134217728,1073741824]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 65 65 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[14,40,7,8,3,12,27,30,29,9,26,50,10,15,47,18],[21,43,4,16,39,57,20,41,65,66,48,52,1,67,6,13],[22,70,71,72,75,78,79,42,0,19,73,34,49,56,68,69],[74,77,54,11,17,76,80,81,28,82,38,46,86,2,25,35],[83,84,85,87,88,89,62,63,5,23,24,31,44,45,53,90],[91,92,93,60,61,64,32,33,36,37,51,55,94,95,96,97],[98,99,58,100,101,59,102]]
def s22_d_3 : List (List Nat) := [[w3,w103,w104,w105],[w106,w103,w8,w105],[w107,w3,w8,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
theorem s22_n_3 : 3 = s22_d_3.length := rfl
def s22_d_4_0 : List (List Nat) := [[w3,w108,w4,w109,w10],[w110,w3,w103,w8,w105],[w111,w3,w103,w8,w14],[w3,w103,w8,w105,w112],[w113,w3,w103,w8,w105],[w114,w4,w8,w105,w14],[w3,w4,w115,w105,w14],[w116,w110,w3,w8,w105],[w3,w4,w104,w105,w14],[w110,w3,w104,w105,w14],[w110,w3,w117,w105,w14],[w106,w4,w8,w105,w14],[w3,w118,w8,w105,w14],[w119,w3,w8,w105,w14],[w3,w103,w4,w104,w10],[w107,w3,w4,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_0 : LevelN true s22_T 4 s22_d_4_0 := levelStep_fast (nl := 3) (nx := s22_x_3) (decHints s22_P 12 [16995209346489768924,12040913423]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4_1 : List (List Nat) := [[w106,w103,w4,w8,w10],[w116,w3,w4,w104,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4_1 : LevelN true s22_T 4 s22_d_4_1 := levelStep_fast (nl := 3) (nx := s22_x_3) (decHints s22_P 2 [963087]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_d_4 : List (List Nat) := (s22_d_4_0 ++ s22_d_4_1)
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := (LevelN_append s22_l_4_0 s22_l_4_1)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 18 = s22_d_4.length := rfl
def s22_d_5_0 : List (List Nat) := [[w23,w3,w4,w109,w8,w10],[w3,w4,w109,w8,w10],[w23,w3,w108,w4,w2,w10],[w23,w3,w4,w109,w25,w10],[w3,w4,w109,w25,w10],[w3,w4,w8,w94,w105,w14],[w120,w3,w4,w2,w8,w105],[w3,w4,w8,w121,w10,w14],[w122,w3,w4,w2,w8,w123],[w3,w4,w8,w123,w14],[w124,w3,w4,w8,w105,w14],[w3,w4,w8,w125,w10,w14],[w3,w103,w4,w8,w105,w14],[w3,w103,w8,w105,w14],[w116,w3,w4,w8,w105,w14],[w110,w3,w4,w8,w105,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_0 : LevelN true s22_T 5 s22_d_5_0 := levelStep_fast (nl := 18) (nx := s22_x_4) (decHints s22_P 70 [4382281497692719028,15788455342097773116,10222287754444377485,343718588673022843,16977879277723403294,5565865210896195147,10107423111313661341,260089986436348]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_1 : List (List Nat) := [[w110,w3,w8,w105,w14],[w3,w4,w8,w105,w14,w126],[w127,w3,w4,w8,w105,w14],[w3,w4,w8,w105,w14,w112],[w113,w3,w4,w8,w105,w14],[w110,w3,w103,w4,w8,w10],[w3,w103,w4,w8,w10,w128],[w3,w103,w4,w8,w10,w112],[w113,w3,w103,w4,w8,w10],[w114,w4,w8,w10,w14],[w3,w4,w115,w10,w14],[w116,w110,w3,w4,w8,w10],[w116,w113,w3,w4,w8,w10],[w110,w3,w4,w104,w10,w14],[w3,w4,w104,w10,w14],[w110,w3,w117,w4,w10,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_1 : LevelN true s22_T 5 s22_d_5_1 := levelStep_fast (nl := 18) (nx := s22_x_4) (decHints s22_P 74 [17058433948335512669,17711187097799383948,13748298002024304608,3528074826887314862,8698903652722400589,13650444563872517589,15374651531834330349,16268513526888253581,42079334896]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5_2 : List (List Nat) := [[w106,w4,w8,w10,w14],[w3,w118,w4,w8,w10,w14],[w119,w3,w4,w8,w10,w14],[w3,w4,w129,w8,w10,w14],[w3,w130,w4,w8,w10,w14],[w3,w4,w131,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_5_2 : LevelN true s22_T 5 s22_d_5_2 := levelStep_fast (nl := 18) (nx := s22_x_4) (decHints s22_P 36 [8994831592825849309,2048308863663476567,11891874798872883440,14108950787933397488,3]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_d_5 : List (List Nat) := (s22_d_5_0 ++ (s22_d_5_1 ++ s22_d_5_2))
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := (LevelN_append s22_l_5_0 (LevelN_append s22_l_5_1 s22_l_5_2))
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 38 = s22_d_5.length := rfl
def s22_d_6_0 : List (List Nat) := [[w4,w1,w2,w25,w10],[w3,w108,w4,w2,w8,w10],[w23,w3,w4,w2,w8,w10],[w3,w108,w4,w2,w25,w10],[w23,w3,w4,w2,w25,w10],[w3,w4,w2,w8,w94,w10,w105],[w122,w3,w4,w2,w8,w94,w10],[w3,w4,w8,w94,w10,w14],[w120,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w123]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_0 : LevelN true s22_T 6 s22_d_6_0 := levelStep_fast (nl := 38) (nx := s22_x_5) (decHints s22_P 286 [16839487041055601186,16149516004414296465,14757113027897372967,5095458162978034636,12694287258269917745,7724432784694851254,15799526966923848491,17447562076585978747,3462987670796042529,12746791352536643513,11297729446248812839,13958544969414003001,13971128576384348210,17488439612236018354,12957334630546088448,12696423268546491607,1122408961611990453,8867124991792494512,456464533297312108,13170314651353627397,13075511040689923427,8592886790304247731,13241459469498528532,801836507059138787,13101181455902571531,230548979178750128]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_1 : List (List Nat) := [[w124,w3,w4,w2,w8,w10,w105],[w122,w124,w3,w4,w2,w8,w10],[w124,w3,w4,w8,w10,w14],[w122,w3,w4,w2,w8,w105],[w3,w4,w8,w105,w14],[w3,w4,w2,w8,w10,w105,w126],[w127,w3,w4,w2,w8,w10,w105],[w122,w3,w4,w2,w8,w132,w10],[w133,w122,w3,w4,w2,w8,w10],[w3,w103,w4,w8,w10,w14],[w3,w4,w8,w10,w14,w128],[w116,w3,w4,w8,w10,w14],[w110,w3,w4,w8,w10,w14],[w3,w4,w8,w10,w14,w112]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_1 : LevelN true s22_T 6 s22_d_6_1 := levelStep_fast (nl := 38) (nx := s22_x_5) (decHints s22_P 268 [70952589467032619,6183641327141782795,6200061843333402629,3390229835390054,5478345281289450271,13594897021831781484,17637520338739580349,6578277621091486816,15551862934656482797,12703249183909024049,4900743662566864100,12415137447987381428,17946581695151950667,11732000304216755104,11918046043766787885,4753750649725481690,6133717307580517259,10068991636427929191,13476893731528777591,3409839893607248059,1220551280494884451,13527632111952902987,9828522262144184591,17730485103567589456,7377728885803781952,7435253934762776150,6]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6_2 : List (List Nat) := [[w113,w3,w4,w8,w10,w14],[w3,w134,w4,w2,w8,w10],[w135,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_6_2 : LevelN true s22_T 6 s22_d_6_2 := levelStep_fast (nl := 38) (nx := s22_x_5) (decHints s22_P 95 [4640276574236902784,11742871482146317828,17514329997122337295,8593768259057267248,4044093858479407124,18249485482987741875,18230574677369533175,18271659076287992065,31830835]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_d_6 : List (List Nat) := (s22_d_6_0 ++ (s22_d_6_1 ++ s22_d_6_2))
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := (LevelN_append s22_l_6_0 (LevelN_append s22_l_6_1 s22_l_6_2))
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 27 = s22_d_6.length := rfl
def s22_d_7_0 : List (List Nat) := [[w3,w4,w1,w2,w8,w10],[w21,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w25,w10],[w3,w4,w2,w25,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_0 : LevelN true s22_T 7 s22_d_7_0 := levelStep_fast (nl := 27) (nx := s22_x_6) (decHints s22_P 180 [15837838468453282786,9284657782869047522,1138227101239738584,13105501545386494395,12818030861573004169,9332702849790888774,14856445131464213379,967078733824074272,16144678465447136648,153441321907696167,3536191096451346978,1274818990115578859,1953226201528733979,7926635515428873184,1955160519017159458,135585040723819806,126]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_1 : List (List Nat) := [[w26,w3,w4,w2,w10],[w3,w4,w2,w8,w94,w10],[w124,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w105]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_1 : LevelN true s22_T 7 s22_d_7_1 := levelStep_fast (nl := 27) (nx := s22_x_6) (decHints s22_P 204 [2279374164657574418,18103207954441176762,2536409571381082939,1377558257201298611,3761034809437862702,18157261333345285171,4594572133330522427,3760806006721557040,3701167456606434060,867800596742671107,1233436671120315153,3535531151889338673,1202673060646269201,144117395655561521,13970304154891787936,2165035839341080074,13625589960492624458,11819813771219]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7_2 : List (List Nat) := [[w122,w3,w4,w2,w8,w10],[w3,w4,w8,w10,w14],[w3,w4,w2,w8,w10,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_7_2 : LevelN true s22_T 7 s22_d_7_2 := levelStep_fast (nl := 27) (nx := s22_x_6) (decHints s22_P 116 [3362863666539192352,13840075474529489364,12500898683228913162,16149533330465882141,3307358584070351,7052778789296731663,78215152453773583,16555234429273768209,3329320323606846993,3761407511192540447,18760702615900]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_d_7 : List (List Nat) := (s22_d_7_0 ++ (s22_d_7_1 ++ s22_d_7_2))
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := (LevelN_append s22_l_7_0 (LevelN_append s22_l_7_1 s22_l_7_2))
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 11 = s22_d_7.length := rfl
def s22_d_8 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 11) (nx := s22_x_7) (decHints s22_P 38 [2581339126283054514,1713269043930080465,13926332724103071936,25]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 13979386551868637696
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s8_B s8_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[9,14,15],[1,6,7,8,10,11,12,13])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [512,16384,32768]
def s23_QM : List Nat := [2,64,128,256,1024,2048,4096,8192]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 255 3 8 256 65793 16777215 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [2016]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 9220135025229725684
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s24_B s8_B s8_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(14757395258967641292,4,[2,3,0],true)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[],[2]],[2,4,7,8,11,12,13,14],[0,3,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,16,128,256,2048,4096,8192,16384]
def s24_QM : List Nat := [1,8,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 2 2 7 8 3 8 2396745 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,7,6,3,4]]
def s24_d_3 : List (List Nat) := [[w3,w4,w48,w83],[w79,w4,w2,w8],[w3,w136,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 3 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w3,w4,w48,w2,w8],[w3,w4,w2,w8,w83],[w78,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 3) (nx := s24_x_3) (decHints s24_P 6 [3227682]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 3 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 3) (nx := s24_x_4) (decHints s24_P 10 [59727393972240]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 4572349290201235316
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[2,4,6,8,11,13],[0,3,7,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,16,64,256,2048,8192]
def s25_QM : List Nat := [1,8,128,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 6 5 32 34636833 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_5 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [45024]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 6340891745068212082
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s26_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (12297829382473034410,6,[4,2,1,3],true) := mkSlice (w := 1) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,6,[1,0,3,4],false) := mkSlice (w := 0) s26_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (56294136361779,5,[0,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_6 : SliceProp true s26_R s26_T (71777214294589695,4,[1,0,2,4],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_7 : SliceProp true s26_R s26_T (723401728380766730,4,[3,4,1],true) := mkSlice (w := 1) s26_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_8 : SliceProp true s26_R s26_T (1095216660735,3,[1,0,2],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_9 : SliceProp true s26_R s26_T (187647121205930,3,[3,2,1],true) := mkSlice (w := 1) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,6,[4,2,1,3],true),(14757395258967641292,6,[0,2,3,4],false),(1085102592571150095,6,[1,0,3,4],false),(56294136361779,5,[0,2,3],false),(281470681808895,6,[1,0,2,3],false),(71777214294589695,4,[1,0,2,4],false),(723401728380766730,4,[3,4,1],true),(1095216660735,3,[1,0,2],false),(187647121205930,3,[3,2,1],true)]
set_option maxRecDepth 16384 in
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
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(3,1,2),(3,4,0)]),(1,[(3,1,3)]),(3,[(0,0,1),(2,1,2)]),(4,[(3,1,2),(3,3,0)]),(2,[(1,1,2),(0,4,0)]),(4,[]),(2,[(1,1,3),(0,4,0)]),(5,[(3,0,1),(0,1,2)]),(3,[(3,0,1)]),(2,[(2,2,3)]),(1,[(3,0,3),(3,4,2)]),(5,[(3,0,1),(1,4,3)]),(5,[(2,1,3),(1,4,2)]),(6,[]),(7,[]),(3,[]),(5,[]),(8,[]),(0,[(2,0,2),(1,4,1)]),(2,[(2,0,2),(1,4,1)]),(5,[(2,1,3),(3,4,2)]),(0,[(2,0,2),(3,4,1)]),(2,[(2,0,2),(3,4,1)]),(4,[(2,0,2)]),(1,[(1,0,3),(2,4,1)]),(4,[(0,1,2)]),(4,[(3,1,2)]),(4,[(2,1,2),(3,3,0)]),(1,[(3,0,3),(1,4,2)]),(0,[(1,1,2)]),(1,[(1,1,3)]),(3,[(0,0,1)]),(4,[(1,1,2)]),(0,[(3,1,2)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,1,3)]),(1,[(1,0,1)]),(2,[(1,2,3)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(9,[]),(5,[(2,1,2)]),(0,[(2,0,1),(1,1,3)]),(2,[(2,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2),(1,4,3)]),(0,[(0,0,2),(1,2,3)]),(5,[(2,1,3)]),(0,[(2,0,2)]),(2,[(2,0,2)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(5,[(0,1,2)]),(2,[(2,0,3)]),(5,[(2,2,3)]),(3,[(3,2,3)]),(3,[(0,2,3)]),(4,[(2,1,2)]),(3,[(2,2,3),(3,4,1)]),(3,[(2,2,3),(1,4,0)]),(2,[(0,0,2)]),(0,[(0,0,2)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,4,5,6,8,9,10,11,12,14,16,18,19,21,23,25,26,28,30],[0,2,3,7,13,15,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,16,32,64,256,512,1024,2048,4096,16384,65536,262144,524288,2097152,8388608,33554432,67108864,268435456,1073741824]
def s26_QM : List Nat := [1,4,8,128,8192,32768,134217728,536870912,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 66 66 511 19 9 512 (ofL [18049651735527937,144397213884223496,4406653255744]) (ofL [1152921504606846975,1152921504606846975,2251799813685247]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[1,18,19,16,8,0,4,20,17,2,33,42,29,43,44,35],[40,11,34,15,51,32,36,66,6,71,74,21,22,72,37,38],[75,90,52,53,54,58,70,26,76,80,55,67,69,73,12,78],[39,47,48,104,124,68,77,79,82,83,87,88,91,135,146,150],[81,93,45,95,101,102,103,105,109,110,112,128,134,139,145,148],[151,157,23,27,84,86,98,100,107,111,115,117,118,119,120,122],[130,152,153,170,59,180,182,64,65,3,7,9,24,25,41,85],[89,94,96,97,99,106,108,113,116,121,123,125,126,129,131,132],[133,136,147,149,155,156,56,168,171,173,178,179,203,204,5,13],[28,31,92,114,127,137,138,140,141,142,143,144,154,158,159,160],[161,163,165,169,172,174,175,176,185,188,190,191,192,193,194,195],[198,61,205,208,10,14,30,46,49,50,162,57,164,166,167,177],[181,183,184,186,187,189,196,60,197,199,200,201,202,206,207,62],[63,209,210]]
def s26_d_4_0 : List (List Nat) := [[w0,w79,w8,w83,w10],[w91,w137,w2,w8,w10],[w138,w3,w2,w8,w10],[w91,w139,w2,w8,w10],[w91,w140,w2,w8,w32],[w91,w3,w2,w141,w32],[w142,w3,w2,w8,w32],[w142,w3,w2,w8,w92],[w143,w68,w4,w2,w112],[w139,w4,w71,w8,w10],[w58,w3,w4,w144,w10],[w3,w4,w2,w144,w32],[w73,w140,w4,w2,w32],[w145,w139,w2,w8,w10],[w146,w3,w4,w2,w32],[w147,w3,w4,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4_0 : LevelN true s26_T 4 s26_d_4_0 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_d_4_1 : List (List Nat) := [[w148,w149,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4_1 : LevelN true s26_T 4 s26_d_4_1 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_d_4 : List (List Nat) := (s26_d_4_0 ++ s26_d_4_1)
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := (LevelN_append s26_l_4_0 s26_l_4_1)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 17 = s26_d_4.length := rfl
def s26_d_5_0 : List (List Nat) := [[w58,w0,w3,w8,w83,w10],[w58,w0,w79,w2,w8,w10],[w0,w79,w2,w8,w10],[w91,w150,w2,w8,w83,w10],[w91,w150,w2,w8,w10],[w58,w91,w3,w8,w83,w10],[w91,w3,w2,w8,w10,w112],[w151,w91,w3,w2,w8,w10],[w91,w3,w2,w8,w10,w41],[w152,w91,w3,w2,w8,w10],[w58,w91,w3,w8,w10,w14],[w91,w140,w2,w8,w10,w14],[w91,w140,w2,w8,w10],[w91,w3,w2,w8,w14,w32],[w91,w3,w2,w141,w8,w10],[w113,w91,w3,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_0 : LevelN true s26_T 5 s26_d_5_0 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 42 [7413767417002395083,17506987319292551115,7213932816765443887,13589607203723277648,21129554923]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_1 : List (List Nat) := [[w81,w91,w3,w2,w8,w10],[w153,w91,w3,w2,w8,w32],[w153,w142,w3,w2,w8,w10],[w142,w3,w2,w8,w10],[w91,w3,w2,w154,w8,w10],[w155,w150,w4,w2,w8,w10],[w155,w3,w4,w71,w8,w10],[w3,w4,w2,w8,w10,w156],[w157,w3,w4,w2,w8,w10],[w158,w140,w4,w2,w8,w10],[w3,w4,w2,w8,w159,w10],[w158,w3,w4,w2,w8,w32],[w7,w150,w4,w8,w83,w10],[w7,w3,w4,w8,w10,w112],[w151,w7,w3,w4,w8,w10],[w7,w140,w4,w8,w10,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_1 : LevelN true s26_T 5 s26_d_5_1 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 19 [17608860332953736492,36970757879704645]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_2 : List (List Nat) := [[w7,w3,w4,w8,w14,w32],[w113,w7,w3,w4,w8,w10],[w160,w3,w4,w2,w8,w10],[w7,w3,w4,w154,w8,w10],[w73,w68,w4,w71,w8,w10],[w73,w68,w4,w53,w8,w10],[w73,w68,w4,w2,w83,w10],[w3,w4,w2,w8,w10,w161],[w162,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w67,w14],[w3,w4,w2,w163,w8,w10],[w143,w68,w4,w2,w83,w10],[w143,w68,w4,w2,w8,w14],[w143,w68,w4,w2,w32],[w68,w3,w4,w2,w10,w112],[w151,w68,w3,w4,w2,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_2 : LevelN true s26_T 5 s26_d_5_2 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 18 [8071065946027005448,16482231]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_3 : List (List Nat) := [[w164,w3,w4,w2,w8,w10],[w68,w3,w4,w2,w14,w32],[w68,w3,w4,w2,w154,w10],[w73,w3,w4,w71,w83,w10],[w3,w4,w71,w8,w10,w72],[w165,w3,w4,w71,w8,w10],[w73,w3,w4,w71,w10,w32],[w153,w73,w3,w4,w71,w10],[w3,w4,w71,w8,w83,w10],[w3,w4,w71,w8,w10,w14],[w3,w4,w2,w8,w10,w166],[w167,w3,w4,w2,w8,w10],[w3,w4,w71,w8,w10,w166],[w167,w3,w4,w71,w8,w10],[w3,w4,w71,w8,w10,w32],[w153,w3,w4,w71,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_3 : LevelN true s26_T 5 s26_d_5_3 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 22 [2762508804750598914,13961652278013957595,0]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_4 : List (List Nat) := [[w73,w150,w4,w2,w8,w10],[w3,w4,w53,w8,w10,w72],[w165,w3,w4,w53,w8,w10],[w73,w3,w4,w53,w10,w32],[w153,w73,w3,w4,w53,w10],[w165,w3,w4,w2,w8,w72],[w73,w3,w4,w2,w72,w32],[w168,w3,w2,w8,w10,w72],[w169,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w72,w32],[w73,w3,w4,w170,w8,w10],[w165,w3,w4,w170,w8,w10],[w3,w4,w2,w170,w8,w10],[w3,w4,w170,w8,w10],[w165,w3,w4,w171,w8,w10],[w165,w3,w4,w2,w8,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_4 : LevelN true s26_T 5 s26_d_5_4 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 20 [14364356324454503413,10052588655587182428,1]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_5 : List (List Nat) := [[w73,w58,w3,w4,w83,w10],[w73,w150,w4,w2,w83,w10],[w73,w3,w4,w2,w10,w112],[w151,w73,w3,w4,w2,w10],[w73,w3,w4,w2,w10,w41],[w152,w73,w3,w4,w2,w10],[w73,w58,w3,w4,w10,w14],[w172,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w144,w10],[w73,w140,w4,w2,w8,w10],[w73,w3,w4,w2,w14,w32],[w153,w73,w3,w4,w2,w32],[w73,w81,w3,w4,w2,w10],[w153,w73,w3,w173,w2,w10],[w73,w3,w4,w2,w154,w10],[w58,w3,w4,w174,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_5 : LevelN true s26_T 5 s26_d_5_5 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 18 [12807394960025174017,9606849615069]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_6 : List (List Nat) := [[w175,w3,w4,w2,w8,w10],[w3,w4,w2,w174,w8,w32],[w176,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w177,w14],[w143,w3,w4,w170,w8,w10],[w3,w4,w2,w8,w178,w10],[w179,w3,w4,w2,w8,w10],[w143,w150,w4,w2,w8,w10],[w143,w3,w4,w2,w8,w112],[w180,w3,w4,w2,w8,w10],[w143,w3,w4,w2,w8,w41],[w143,w58,w3,w4,w8,w14],[w143,w140,w4,w2,w8,w14],[w143,w113,w3,w4,w2,w8],[w143,w81,w3,w4,w2,w8],[w3,w4,w2,w8,w10,w181]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_6 : LevelN true s26_T 5 s26_d_5_6 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 16 [8221049264174875275,1824]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_7 : List (List Nat) := [[w79,w3,w4,w8,w83,w10],[w151,w3,w4,w2,w8,w32],[w151,w3,w4,w2,w8,w112],[w137,w3,w4,w2,w8,w10],[w113,w3,w4,w2,w10,w112],[w182,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w183],[w79,w3,w4,w8,w10,w14],[w139,w3,w4,w2,w8,w10],[w139,w4,w2,w8,w10],[w113,w58,w3,w4,w10,w14],[w3,w4,w2,w8,w184,w10],[w140,w3,w4,w2,w8,w32],[w185,w3,w4,w2,w8,w14],[w3,w4,w2,w141,w14,w32],[w3,w4,w2,w141,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_7 : LevelN true s26_T 5 s26_d_5_7 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 31 [15822794006059170993,15797745348907718363,1963221903106956227]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_8 : List (List Nat) := [[w113,w3,w4,w2,w14,w32],[w3,w4,w2,w141,w10,w112],[w146,w3,w4,w2,w8,w10],[w139,w4,w2,w8,w10,w14],[w152,w113,w3,w4,w2,w10],[w186,w3,w4,w2,w8,w10],[w3,w4,w2,w187,w8,w10],[w3,w4,w170,w8,w10,w32],[w188,w3,w4,w2,w8,w10],[w149,w3,w4,w2,w8,w32],[w3,w4,w2,w154,w8,w32],[w149,w3,w173,w2,w8,w10],[w189,w149,w3,w2,w8,w10],[w3,w4,w2,w190,w8,w10],[w3,w173,w2,w154,w8,w10],[w153,w148,w3,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_8 : LevelN true s26_T 5 s26_d_5_8 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 22 [13311373109471826163,6095019414524613453,906847]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_d_5_9 : List (List Nat) := [[w191,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_5_9 : LevelN true s26_T 5 s26_d_5_9 := levelStep_fast (nl := 17) (nx := s26_x_4) (decHints s26_P 0 []) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_d_5 : List (List Nat) := (((s26_d_5_0 ++ s26_d_5_1) ++ (s26_d_5_2 ++ (s26_d_5_3 ++ s26_d_5_4))) ++ ((s26_d_5_5 ++ s26_d_5_6) ++ (s26_d_5_7 ++ (s26_d_5_8 ++ s26_d_5_9))))
set_option maxRecDepth 16384 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := (LevelN_append (LevelN_append (LevelN_append s26_l_5_0 s26_l_5_1) (LevelN_append s26_l_5_2 (LevelN_append s26_l_5_3 s26_l_5_4))) (LevelN_append (LevelN_append s26_l_5_5 s26_l_5_6) (LevelN_append s26_l_5_7 (LevelN_append s26_l_5_8 s26_l_5_9))))
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 145 = s26_d_5.length := by decide +kernel
def s26_d_6_0 : List (List Nat) := [[w0,w3,w2,w8,w83,w10],[w58,w0,w3,w2,w8,w10],[w91,w3,w2,w8,w83,w10],[w58,w91,w3,w2,w8,w10],[w91,w3,w2,w8,w10,w14],[w91,w3,w2,w8,w10,w32],[w153,w91,w3,w2,w8,w10],[w66,w3,w4,w2,w8,w10],[w155,w3,w4,w2,w8,w10],[w158,w3,w4,w2,w8,w10],[w7,w3,w4,w8,w83,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_0 : LevelN true s26_T 6 s26_d_6_0 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 285 [11537843715723451051,5167806594761680816,1800706836417355,1953226227443226125,13237882188159740852,4366163661882374076,11574457875864544201,14153524912860489392,16960563432703738578,14392295345638258362,7776426959869101748,5032164243150724203,15399412805599598041,4961958561633207515,1106809001839182955,17956970206475873093,14991076543567694643,16495916727904529228,4412757924491796177,13099317011303902105,4806101927589762118,8253025922310161645,6455258985169806883,12260703910616260623,8499281737763107087,1661653395955024748,7201794607816411185,7969327618560]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_1 : List (List Nat) := [[w7,w3,w4,w8,w10,w14],[w7,w3,w4,w2,w8,w10,w32],[w153,w7,w3,w4,w2,w8,w10],[w73,w68,w4,w2,w8,w10],[w68,w3,w4,w2,w192,w8,w10],[w3,w4,w2,w192,w8,w10],[w3,w4,w2,w8,w10,w67],[w193,w3,w4,w2,w8,w10],[w143,w68,w4,w2,w8,w10],[w68,w3,w4,w2,w8,w83,w10],[w68,w3,w4,w2,w83,w10],[w58,w68,w3,w4,w2,w10],[w68,w3,w4,w2,w8,w10,w14],[w68,w3,w4,w2,w10,w32],[w153,w68,w3,w4,w2,w10],[w73,w3,w4,w2,w71,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_1 : LevelN true s26_T 6 s26_d_6_1 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 276 [2306450500249017617,17802547909790655920,1266628665424945095,1733800062091747570,7053905804523651,4093780239083086069,10739399465634969655,4593937706298914453,10797370213971921706,2320323306525106069,6141108020533472032,3653176531453457393,8223018178300028707,9088113956366389031,9309374243895345943,18378968875497692840,3709333319813431747,15129588373332787990,17435651839742447410,16192536545125154575,2299077744418234226,3107483893939244927,2500354535347925760,3393463386269463091,24672]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_2 : List (List Nat) := [[w73,w3,w4,w71,w8,w10],[w3,w4,w2,w71,w8,w10],[w3,w4,w71,w8,w10],[w155,w73,w3,w4,w2,w8,w10],[w73,w3,w4,w53,w8,w10],[w73,w3,w4,w2,w8,w10,w72],[w3,w4,w2,w8,w10,w72],[w165,w73,w3,w4,w2,w8,w10],[w165,w3,w4,w2,w8,w10],[w73,w3,w4,w2,w8,w83,w10],[w73,w3,w4,w2,w83,w10],[w73,w58,w3,w4,w2,w8,w10],[w73,w58,w3,w4,w2,w10],[w73,w3,w4,w2,w8,w10,w14],[w73,w3,w4,w2,w8,w10,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_2 : LevelN true s26_T 6 s26_d_6_2 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 264 [7027880533380852239,11598573004842530998,9250479870032671462,3422752936824409116,15136600046507624068,872585626210403577,872725380381543452,10058210666745325707,9679064129095081867,4549745303792615439,17532357186599392242,6122336590238261060,2454350973627232543,16336541751262022780,10778745982073973505,11178492135983913567,13314319599044067842,826887785250172787,7851461212955040149,804773189479633007,77739437176436491,1913239258499353866,8426773667803922479,1623634810336406016,17294130850640179443,9668980344652626480,17782981201350500159,17590960046790496022,49577125220458321,1643753591]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_3 : List (List Nat) := [[w73,w3,w4,w2,w10,w32],[w153,w73,w3,w4,w2,w8,w10],[w153,w73,w3,w4,w2,w10],[w3,w4,w2,w174,w8,w10],[w158,w143,w3,w4,w2,w8,w10],[w193,w143,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w177,w10],[w165,w143,w3,w4,w2,w8,w10],[w3,w4,w2,w194,w8,w10],[w143,w3,w4,w2,w8,w83,w10],[w143,w58,w3,w4,w2,w8,w10],[w143,w3,w4,w2,w8,w14],[w143,w3,w4,w2,w8,w32],[w150,w3,w4,w2,w8,w83,w10],[w150,w3,w4,w2,w8,w10],[w155,w3,w4,w2,w8,w83,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_3 : LevelN true s26_T 6 s26_d_6_3 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 282 [3005676822977507511,11172023789723590658,17488162632186351564,2251731985356307297,17613521203996373942,1296543197462667089,6435679197513591586,17560524187330917817,13038267709530313719,4254565258507289528,144743177716294579,17382514930469911383,9257547323633432,152624495437247154,3680442659527439106,14191747539467776555,9435189640781589563,2985628645484084018,8570776363238352119,16208707620180071199,3337031283745910619,1109842923227153138,810660028414114614,17343369909029173003,4547792998610268034,11554430901603169526,12262263060139413510,9726177581282947834,2949678127]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_4 : List (List Nat) := [[w58,w3,w4,w8,w83,w10],[w3,w4,w2,w8,w83,w10,w32],[w153,w3,w4,w2,w8,w83,w10],[w3,w4,w2,w8,w83,w10,w112],[w3,w4,w2,w8,w10,w112],[w151,w3,w4,w2,w8,w83,w10],[w151,w3,w4,w2,w8,w10],[w58,w79,w3,w4,w2,w8,w10],[w79,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w41],[w152,w3,w4,w2,w8,w10],[w58,w3,w4,w8,w10,w14],[w140,w3,w4,w2,w8,w10,w14],[w140,w3,w4,w2,w8,w10],[w158,w3,w4,w2,w8,w10,w14],[w3,w4,w2,w8,w14,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_4 : LevelN true s26_T 6 s26_d_6_4 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 307 [3527422191645881587,1490979490480197990,3407979134650594242,2301612155514669866,13020025293866464436,13488189013407390036,55438175932424948,1234297782175094415,17816235922367947506,5405996032250630083,7148916169145382448,2377918652421790101,2191808463772120975,13319106678992102248,5694686218685480881,12761966135350074125,3688925360492845844,13373779499574833152,3873572537733166417,1232609533098669343,9061719783122279282,13194169662053660207,13619204205065500529,6562009705343285311,3976582757657631125,9634554472094695696,13042265868895604571,2277921210749618235,573663555972231675,17541926416428188447,3537315975989985047]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6_5 : List (List Nat) := [[w3,w4,w2,w141,w8,w10,w14],[w3,w4,w2,w141,w8,w10],[w3,w4,w2,w8,w10,w14,w112],[w152,w3,w4,w2,w8,w10,w14],[w113,w3,w4,w2,w8,w10,w14],[w113,w3,w4,w2,w8,w10],[w185,w3,w4,w2,w8,w10],[w165,w3,w4,w2,w8,w10,w32],[w3,w4,w2,w8,w10,w32,w112],[w81,w3,w4,w2,w8,w10],[w153,w3,w4,w2,w8,w32],[w153,w149,w3,w4,w2,w8,w10],[w149,w3,w4,w2,w8,w10],[w153,w3,w173,w2,w8,w10],[w153,w3,w4,w2,w154,w8,w10],[w3,w4,w2,w154,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6_5 : LevelN true s26_T 6 s26_d_6_5 := levelStep_fast (nl := 145) (nx := s26_x_5) (decHints s26_P 287 [6860247873360107297,1304171770335477445,3616690882657634546,18208885070166697975,5448312412653443867,17545996604913375219,11051427767705239474,1318344066007739413,12435556977717182241,8732359793793747823,9191589112714865836,8133694625945756161,2250564005414827787,509011952229119746,1234572025567451632,8655779935974136603,1979080367368417903,2532698939234579227,3112025146612598046,3687080113741809535,11463236832097324075,12685280063011275251,17992639943893709490,3838324669697727253,4425336614211762303,1383933842254214899,8789073725513577055,13355799009217790448,13020224360161162033,78798612]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_d_6 : List (List Nat) := ((s26_d_6_0 ++ (s26_d_6_1 ++ s26_d_6_2)) ++ (s26_d_6_3 ++ (s26_d_6_4 ++ s26_d_6_5)))
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := (LevelN_append (LevelN_append s26_l_6_0 (LevelN_append s26_l_6_1 s26_l_6_2)) (LevelN_append s26_l_6_3 (LevelN_append s26_l_6_4 s26_l_6_5)))
def s26_x_6 := toC16 s26_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_6 : 90 = s26_d_6.length := by decide +kernel
def s26_d_7_0 : List (List Nat) := [[w0,w3,w2,w8,w10],[w91,w3,w2,w8,w10],[w7,w3,w4,w2,w8,w10],[w68,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_0 : LevelN true s26_T 7 s26_d_7_0 := levelStep_fast (nl := 90) (nx := s26_x_6) (decHints s26_P 158 [15545502022741413973,858311018499753904,5096883033939471262,15667275229829451444,18124880564577467798,94015415839631496,15552855680914416046,1278228574571517910,3525200372774564081,5832590133592441589,4528126433276646365,4896504527286597919,15203078363200368512,10365632160567406451,17540521609343271155,1808]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_1 : List (List Nat) := [[w73,w3,w4,w2,w8,w10],[w143,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w83,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_1 : LevelN true s26_T 7 s26_d_7_1 := levelStep_fast (nl := 90) (nx := s26_x_6) (decHints s26_P 185 [6325741739394731712,4575927973478620952,17481566383270498231,16152645015870980017,10123115358847897288,11599175306853518460,11207840493453806351,11232255714548064155,17559962971902656544,13339596063394172897,954547139967419891,2730357860990205886,2463224986060650526,15261234223170924334,18085789738741930682,4542516833913868192,12817702140960092095,6537322694366114762,11330516504639355196,12776436116926602513,5976926525371393204,587]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_2 : List (List Nat) := [[w58,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w14],[w3,w4,w2,w8,w10,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_2 : LevelN true s26_T 7 s26_d_7_2 := levelStep_fast (nl := 90) (nx := s26_x_6) (decHints s26_P 208 [6607993642049102547,12817698731140106572,15830745404071540513,17514804691230084192,7002923383133885952,12807028752362746337,1234253348716220859,2167564158809371057,2172347176554066365,13110079283635626543,16293532044234873692,1093839544870322753,2459562577941904914,18401428794500316255,16942050390322474769,2237000871245298116,1113008072374858749,6791440955327054003,5726684582175195618,2240296869586696640,1089352481543815668,68111908]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7_3 : List (List Nat) := [[w153,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_7_3 : LevelN true s26_T 7 s26_d_7_3 := levelStep_fast (nl := 90) (nx := s26_x_6) (decHints s26_P 62 [7130639681417089523,1393095064761332820,2171293649400557935,14784187565424780303,3161805180002956075,4594040170564436450,9164616930]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
def s26_d_7 : List (List Nat) := ((s26_d_7_0 ++ s26_d_7_1) ++ (s26_d_7_2 ++ s26_d_7_3))
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := (LevelN_append (LevelN_append s26_l_7_0 s26_l_7_1) (LevelN_append s26_l_7_2 s26_l_7_3))
def s26_x_7 := toC16 s26_d_7
theorem s26_n_7 : 11 = s26_d_7.length := rfl
def s26_d_8 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 11) (nx := s26_x_7) (decHints s26_P 42 [130794610356718773,10778685750610239676,2458878728713901461,187484]) s26_cfg s26_l_7 s26_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 6341067675518631796
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (2459565876494606882,5,[2,3,4],false) := mkSlice (w := 1) s27_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (868082074056920076,4,[3,4,0],true) := mkSlice (w := 2) s27_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (11574427654092267680,4,[1,3,4],true) := mkSlice (w := 5) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s27_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (1095216660735,3,[0,1,2],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_6 : SliceProp true s27_R s27_T (17361641481138401520,5,[1,3,4,0],true) := mkSlice (w := 4) s27_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_7 : SliceProp true s27_R s27_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s27_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_8 : SliceProp true s27_R s27_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) s27_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_9 : SliceProp true s27_R s27_T (13889313184910721216,4,[3,4,0],true) := mkSlice (w := 6) s27_B s8_B s8_L (by decide +kernel)
def s27_Z : List SliceD := [(2459565876494606882,5,[2,3,4],false),(868082074056920076,4,[3,4,0],true),(11574427654092267680,4,[1,3,4],true),(3689348814741910323,6,[0,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(1095216660735,3,[0,1,2],false),(17361641481138401520,5,[1,3,4,0],true),(1085102592571150095,6,[0,1,3,4],false),(281470681808895,4,[0,1,2,3],false),(13889313184910721216,4,[3,4,0],true)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_9
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(2,0,2),(1,3,1)]),(1,[]),(2,[]),(3,[(0,0,3),(1,2,3)]),(4,[(1,0,3),(1,0,1)]),(4,[(1,0,1),(1,0,2)]),(3,[(0,0,2),(0,4,3)]),(0,[(1,1,2)]),(3,[(0,0,2)]),(5,[]),(3,[(0,0,1)]),(6,[]),(7,[(0,0,1)]),(4,[]),(3,[]),(7,[]),(0,[(0,1,2),(1,1,2)]),(7,[(0,2,3),(1,2,3)]),(8,[]),(7,[(3,2,3),(3,4,0)]),(7,[(3,2,3),(3,4,1)]),(4,[(1,0,1)]),(3,[(0,0,1),(2,1,3)]),(0,[(2,1,2)]),(3,[(0,2,3)]),(3,[(2,2,3),(3,4,1)]),(3,[(3,2,3),(3,4,1)]),(3,[(2,1,3),(3,4,2)]),(3,[(0,2,3),(1,2,3)]),(3,[(3,2,3),(3,4,0)]),(3,[(2,2,3),(1,4,1)]),(0,[(2,1,2),(3,3,0)]),(0,[(3,1,2),(3,3,0)]),(0,[(2,1,2),(1,3,0)]),(7,[(2,2,3),(3,4,0)]),(4,[(1,0,1),(3,2,3)]),(9,[]),(4,[(1,2,3),(3,2,3)]),(4,[(3,2,3),(2,2,3)]),(0,[(3,1,2),(1,3,0)]),(9,[(3,1,2)]),(7,[(2,2,3)]),(3,[(0,1,2)]),(4,[(1,0,1),(0,2,3)]),(7,[(0,2,3)]),(7,[(1,2,3)]),(3,[(2,1,3)]),(4,[(3,0,1),(0,2,3)]),(4,[(3,0,1),(3,2,3)]),(4,[(1,0,3),(0,4,2)]),(3,[(1,1,2)]),(3,[(1,1,3)]),(4,[(0,2,3),(1,2,3)]),(4,[(2,2,3),(0,2,3)]),(4,[(1,2,3),(2,2,3)]),(4,[(2,2,3)]),(4,[(3,2,3)]),(4,[(2,2,3),(1,4,0)]),(7,[(2,2,3),(3,4,1)]),(4,[(2,2,3),(3,4,1)]),(4,[(3,0,1)]),(4,[(1,0,2)]),(4,[(3,0,2)]),(4,[(0,2,3)]),(4,[(1,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[],[3]],[2,4,5,6,8,9,10,11,13,15,16,17,18,19,21,23,24,25,26,28,30],[0,1,3,7,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,16,32,64,256,512,1024,2048,8192,32768,65536,131072,262144,524288,2097152,8388608,16777216,33554432,67108864,268435456,1073741824]
def s27_QM : List Nat := [1,2,8,128,134217728,536870912,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 65 65 127 21 7 128 (ofL [72624976668147841,580999813345182728,1056832]) (ofL [1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[1,11,9,14,15,2,23,7,21,13,18,41,10,24,28,36],[5,44,16,43,45,19,29,65,17,55,30,64,68,71,72,82],[84,66,73,76,79,83,12,25,101,106,118,52,87,8,70,74],[75,77,78,80,103,26,105,115,35,63,81,102,57,61,3,69],[90,92,93,86,95,99,100,91,110,133,134,146,42,0,89,67],[85,104,109,117,121,122,124,132,140,62,4,6,152,98,107,108],[196,31,123,211,126,127,216,131,129,135,136,137,138,139,145,148],[149,39,116,56,60,20,22,198,200,32,119,111,33,34,125,141],[142,130,113,143,147,46,114,153,59,162,163,159,164,167,174,177],[94,173,197,199,202,88,120,112,144,38,234,97,212,47,225,48],[226,228,54,263,264,265,266,267,268,269,278,279,280,157,155,158],[171,175,178,176,179,182,183,27,203,206,128,215,217,220,37,233],[230,236,231,40,180,184,185,181,186,189,194,96,191,192,207,218],[222,223,208,224,232,235,238,242,245,247,246,49,248,251,50,252],[51,253,53,150,151,244,250,160,161,165,166,58,281,282,275,168]]
def s27_d_2 : List (List Nat) := [[w195,w196,w126],[w3,w197,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_2 : LevelN true s27_T 2 s27_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 1) rfl rfl (by decide +kernel)
def s27_x_2 := toC16 s27_d_2
theorem s27_n_2 : 2 = s27_d_2.length := rfl
def s27_d_3_0 : List (List Nat) := [[w198,w199,w4,w32],[w93,w200,w8,w10],[w201,w93,w8,w10],[w93,w196,w202,w32],[w93,w203,w8,w10],[w93,w204,w8,w10],[w205,w3,w196,w94],[w153,w206,w196,w105],[w153,w3,w204,w105],[w207,w196,w202,w32],[w205,w3,w196,w208],[w209,w196,w202,w32],[w205,w3,w196,w126],[w210,w3,w196,w32],[w195,w4,w196,w32],[w3,w4,w197,w32]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_0 : LevelN true s27_T 3 s27_d_3_0 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 4 [1825270987]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_d_3_1 : List (List Nat) := [[w211,w3,w4,w202],[w17,w195,w4,w32],[w212,w206,w4,w10],[w195,w4,w2,w126]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_3_1 : LevelN true s27_T 3 s27_d_3_1 := levelStep_fast (nl := 2) (nx := s27_x_2) (decHints s27_P 1 [203]) s27_cfg s27_l_2 s27_n_2 rfl (by decide +kernel)
def s27_d_3 : List (List Nat) := (s27_d_3_0 ++ s27_d_3_1)
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := (LevelN_append s27_l_3_0 s27_l_3_1)
def s27_x_3 := toC16 s27_d_3
theorem s27_n_3 : 20 = s27_d_3.length := rfl
def s27_d_4_0 : List (List Nat) := [[w199,w4,w2,w202,w32],[w213,w4,w2,w8,w10],[w214,w4,w2,w8,w10],[w198,w3,w4,w2,w32],[w215,w4,w2,w8,w10],[w199,w4,w8,w216,w10],[w217,w199,w4,w8,w10],[w218,w199,w4,w8,w32],[w218,w219,w199,w4,w8],[w198,w199,w4,w8,w10],[w199,w4,w196,w202,w32],[w213,w4,w196,w8,w10],[w199,w4,w204,w8,w10],[w220,w221,w196,w8,w10],[w93,w196,w8,w10,w222],[w223,w93,w196,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_0 : LevelN true s27_T 4 s27_d_4_0 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 8 [1900831377261087]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_1 : List (List Nat) := [[w224,w221,w196,w8,w10],[w93,w196,w202,w8,w10],[w93,w196,w8,w10,w32],[w153,w93,w196,w8,w10],[w153,w221,w196,w8,w10],[w3,w196,w202,w94,w32],[w120,w3,w196,w8,w32],[w206,w196,w8,w10,w105],[w3,w204,w8,w10,w105],[w153,w219,w3,w196,w94],[w206,w196,w8,w94,w10],[w3,w204,w8,w94,w10],[w153,w127,w3,w196,w10],[w120,w3,w225,w8,w10],[w3,w4,w226,w196,w32],[w227,w4,w196,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_1 : LevelN true s27_T 4 s27_d_4_1 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 26 [17704144705495822800,2040394724296159234,1093385363528888108,1026388214]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_2 : List (List Nat) := [[w228,w4,w196,w8,w10],[w3,w4,w229,w216,w10],[w218,w3,w4,w229,w32],[w214,w4,w196,w8,w10],[w3,w4,w196,w230,w32],[w207,w196,w202,w8,w10],[w3,w196,w202,w208,w32],[w198,w3,w4,w196,w32],[w205,w3,w4,w196,w8],[w3,w196,w202,w32,w126],[w205,w3,w4,w196,w202],[w205,w3,w4,w196,w32],[w209,w196,w8,w10,w32],[w206,w4,w196,w10,w32],[w3,w4,w204,w10,w32],[w206,w231,w196,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_2 : LevelN true s27_T 4 s27_d_4_2 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 14 [15481337903565821136,9650134697431]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_3 : List (List Nat) := [[w206,w4,w232,w8,w10],[w206,w4,w204,w8,w10],[w233,w206,w196,w8,w10],[w215,w4,w196,w8,w10],[w153,w206,w4,w196,w10],[w3,w173,w203,w8,w10],[w213,w4,w204,w8,w10],[w153,w3,w4,w204,w10],[w212,w3,w4,w202,w10],[w205,w17,w3,w4,w8],[w205,w17,w3,w4,w202],[w205,w17,w3,w4,w32],[w17,w206,w4,w10,w32],[w212,w149,w4,w8,w10],[w212,w3,w173,w8,w10],[w212,w3,w234,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_3 : LevelN true s27_T 4 s27_d_4_3 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 4 [1291680828]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_4 : List (List Nat) := [[w153,w235,w3,w4,w8],[w17,w206,w231,w8,w10],[w153,w17,w206,w4,w10],[w93,w4,w2,w202,w32],[w205,w3,w4,w2,w94],[w153,w206,w4,w2,w105],[w207,w4,w2,w202,w32],[w205,w3,w4,w2,w208],[w209,w4,w2,w202,w32],[w205,w3,w4,w2,w126],[w210,w3,w4,w2,w32],[w236,w3,w4,w2,w32],[w195,w3,w4,w2,w32],[w195,w4,w2,w32],[w143,w206,w231,w2,w8],[w206,w231,w232,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_4 : LevelN true s27_T 4 s27_d_4_4 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 15 [10114325258977455261,664434066156892]) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4_5 : List (List Nat) := [[w237,w206,w231,w8,w10],[w143,w206,w4,w238,w8],[w239,w149,w4,w8,w10],[w206,w4,w240,w8,w10],[w241,w173,w234,w8,w10],[w237,w242,w231,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4_5 : LevelN true s27_T 4 s27_d_4_5 := levelStep_fast (nl := 20) (nx := s27_x_3) (decHints s27_P 0 []) s27_cfg s27_l_3 s27_n_3 rfl (by decide +kernel)
def s27_d_4 : List (List Nat) := ((s27_d_4_0 ++ (s27_d_4_1 ++ s27_d_4_2)) ++ (s27_d_4_3 ++ (s27_d_4_4 ++ s27_d_4_5)))
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := (LevelN_append (LevelN_append s27_l_4_0 (LevelN_append s27_l_4_1 s27_l_4_2)) (LevelN_append s27_l_4_3 (LevelN_append s27_l_4_4 s27_l_4_5)))
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 86 = s27_d_4.length := by decide +kernel
def s27_d_5_0 : List (List Nat) := [[w199,w4,w2,w202,w8,w10],[w199,w4,w2,w8,w10,w32],[w153,w199,w4,w2,w8,w10],[w3,w4,w2,w8,w216,w10],[w217,w3,w4,w2,w8,w10],[w218,w3,w4,w2,w8,w32],[w218,w219,w3,w4,w2,w8],[w198,w3,w4,w2,w8,w10],[w3,w4,w2,w196,w202,w32],[w206,w4,w2,w196,w8,w10],[w3,w4,w2,w204,w8,w10],[w218,w199,w4,w8,w10],[w199,w4,w196,w202,w8,w10],[w199,w4,w196,w8,w10,w32],[w153,w199,w4,w196,w8,w10],[w93,w196,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_0 : LevelN true s27_T 5 s27_d_5_0 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 99 [14680628336350990768,4869551989705413365,14617413127842627875,4874013466869364417,1352165933987395715,13885705961922895441,9158920678787450819,1274770437027140548,6582888316147203919,16151589252769995565,377785861317]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_1 : List (List Nat) := [[w3,w196,w202,w8,w94,w10],[w3,w196,w8,w94,w10,w32],[w153,w3,w196,w8,w94,w10],[w153,w3,w196,w8,w10,w105],[w120,w3,w196,w8,w10],[w218,w3,w4,w243,w8,w10],[w3,w4,w226,w196,w8,w10],[w3,w4,w196,w8,w244,w10],[w245,w3,w4,w196,w8,w10],[w246,w3,w4,w196,w8,w10],[w218,w3,w4,w229,w8,w10],[w3,w4,w229,w196,w10,w32],[w153,w3,w4,w229,w196,w10],[w3,w4,w196,w8,w216,w10],[w217,w3,w4,w196,w8,w10],[w3,w4,w196,w230,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_1 : LevelN true s27_T 5 s27_d_5_1 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 89 [12898828369596053068,17658434005440148981,9174381129451724785,16155262193894846712,4612030711516235361,17927762112683217139,17293861029759692983,17568841325465366688,14139845079440947376,59085681410]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_2 : List (List Nat) := [[w218,w3,w4,w196,w8,w32],[w218,w219,w3,w4,w196,w8],[w3,w196,w202,w8,w208,w10],[w198,w3,w4,w196,w8,w10],[w153,w3,w4,w196,w202,w10],[w3,w4,w196,w202,w8,w32],[w3,w4,w196,w202,w32],[w3,w196,w8,w10,w32,w126],[w3,w4,w247,w196,w8,w10],[w153,w3,w4,w196,w8,w32],[w153,w149,w4,w196,w8,w10],[w206,w4,w196,w8,w10],[w153,w3,w173,w196,w8,w10],[w153,w3,w4,w234,w8,w10],[w153,w3,w4,w203,w8,w10],[w3,w4,w204,w196,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_2 : LevelN true s27_T 5 s27_d_5_2 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 87 [69736568193270236,9291967689496213971,4255474339341385019,7059690640920780251,2118379330924114735,14121093494291493699,10145971500646106614,13429659051356830047,6899580872159121659,18218175602806687839,4892025030184399308,2623]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_3 : List (List Nat) := [[w3,w4,w204,w8,w10],[w153,w219,w3,w4,w196,w8],[w153,w17,w3,w4,w202,w10],[w17,w3,w4,w202,w8,w32],[w17,w3,w4,w202,w32],[w153,w17,w3,w4,w8,w32],[w153,w212,w3,w4,w8,w10],[w212,w3,w4,w8,w10],[w153,w17,w149,w4,w8,w10],[w17,w206,w4,w8,w10],[w153,w17,w3,w173,w8,w10],[w153,w219,w17,w3,w4,w8],[w220,w221,w4,w2,w8,w10],[w93,w4,w2,w8,w10,w222],[w223,w93,w4,w2,w8,w10],[w224,w221,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_3 : LevelN true s27_T 5 s27_d_5_3 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 81 [17603126459788836781,17316249522436181923,10517329993858530741,8924968136699147187,17596610684055400315,17868348162200645396,646582196312734481,12358711575935514927,734019614554172381,9066574599049949942,5418094840186589340,68167872752]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_4 : List (List Nat) := [[w93,w4,w2,w202,w8,w10],[w93,w4,w2,w8,w10,w32],[w153,w93,w4,w2,w8,w10],[w153,w221,w4,w2,w8,w10],[w3,w4,w2,w202,w94,w32],[w120,w3,w4,w2,w8,w32],[w206,w4,w2,w8,w10,w105],[w153,w219,w3,w4,w2,w94],[w206,w4,w2,w8,w94,w10],[w153,w127,w3,w4,w2,w10],[w3,w4,w2,w202,w83,w32],[w151,w3,w4,w2,w8,w32],[w206,w4,w2,w8,w10,w14],[w206,w4,w2,w8,w83,w10],[w153,w113,w3,w4,w2,w10],[w207,w4,w2,w202,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_4 : LevelN true s27_T 5 s27_d_5_4 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 43 [13330212599897932,12902534822374689581,16210723882929561348,17364296716122183995,1090419581696671247,3386972536516332300,14]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_5 : List (List Nat) := [[w3,w4,w2,w202,w208,w32],[w3,w4,w2,w202,w248,w32],[w205,w3,w4,w2,w8],[w3,w4,w2,w202,w32,w126],[w3,w4,w2,w202,w32,w112],[w205,w3,w4,w2,w202],[w205,w3,w4,w2,w32],[w209,w4,w2,w8,w10,w32],[w206,w4,w2,w10,w32],[w206,w4,w231,w2,w8,w10],[w206,w231,w2,w8,w10],[w206,w249,w2,w8,w10],[w206,w4,w2,w238,w8,w10],[w206,w4,w238,w8,w10],[w206,w4,w250,w8,w10],[w206,w4,w251,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_5 : LevelN true s27_T 5 s27_d_5_5 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 73 [13665296702550556207,4606191775783123487,17523289882072392689,2688443309318156146,17443561893421890078,11767854095847669617,9582159676021130738,12302633114407271775,4585414600980103674,699060]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5_6 : List (List Nat) := [[w233,w206,w4,w2,w8,w10],[w206,w4,w2,w252,w8,w10],[w253,w206,w4,w2,w8,w10],[w165,w206,w4,w2,w8,w10],[w153,w206,w4,w2,w10],[w153,w3,w173,w234,w8,w10],[w153,w254,w3,w173,w8,w10],[w3,w249,w2,w238,w8,w10],[w3,w249,w238,w8,w10],[w3,w249,w250,w8,w10],[w206,w3,w4,w238,w8,w10],[w143,w219,w3,w4,w238,w8],[w153,w239,w3,w4,w8,w10],[w153,w3,w4,w255,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5_6 : LevelN true s27_T 5 s27_d_5_6 := levelStep_fast (nl := 86) (nx := s27_x_4) (decHints s27_P 45 [18171885933516709837,11745334731906218736,3030469528090375823,17302636390234369453,18424389856646283144,14026491780962]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_d_5 : List (List Nat) := ((s27_d_5_0 ++ (s27_d_5_1 ++ s27_d_5_2)) ++ ((s27_d_5_3 ++ s27_d_5_4) ++ (s27_d_5_5 ++ s27_d_5_6)))
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := (LevelN_append (LevelN_append s27_l_5_0 (LevelN_append s27_l_5_1 s27_l_5_2)) (LevelN_append (LevelN_append s27_l_5_3 s27_l_5_4) (LevelN_append s27_l_5_5 s27_l_5_6)))
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_5 : 110 = s27_d_5.length := by decide +kernel
def s27_d_6_0 : List (List Nat) := [[w199,w4,w2,w8,w10],[w3,w4,w2,w229,w8,w10],[w218,w3,w4,w2,w8,w10],[w3,w4,w2,w196,w202,w8,w10],[w3,w4,w2,w196,w8,w10,w32],[w153,w3,w4,w2,w196,w8,w10],[w199,w4,w196,w8,w10],[w3,w196,w8,w94,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_0 : LevelN true s27_T 6 s27_d_6_0 := levelStep_fast (nl := 110) (nx := s27_x_5) (decHints s27_P 221 [9805996136247860104,1016409309246790417,17783784450364785121,3748173675310112577,3752043852182077727,3031205192714617905,3680624259338936994,1537153694386889731,13597145527685815809,8940702583589373624,2994648841405970284,3506325521704096317,820815911267221780,16509786948127738098,12695114093694098197,15099494355156472033,280828330343253974,4963000166325473371,18069796110920975360,1374806264]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_1 : List (List Nat) := [[w3,w4,w229,w196,w8,w10],[w218,w3,w4,w196,w8,w10],[w3,w4,w196,w202,w8,w10],[w3,w4,w196,w8,w10,w32],[w153,w3,w4,w196,w8,w10],[w17,w3,w4,w202,w8,w10],[w17,w3,w4,w8,w10,w32],[w153,w17,w3,w4,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_1 : LevelN true s27_T 6 s27_d_6_1 := levelStep_fast (nl := 110) (nx := s27_x_5) (decHints s27_P 290 [1293448174786413909,17374605964459642947,15272585687779578194,1108162649978499345,17529140269490210903,1197835409442337152,742813567761339729,1231751111271665408,10055251037526356079,12901140589913540792,17374090327912075314,7998672043160486320,9504703490840971729,2234755869290641287,17969144767208190726,15091281913860701446,7416420539699494601,32074171357001864,356085434668757856,14296655215236609439,17802559755983199849,3128746078609661049,5940057070998603444,8355425490538660611,13004622691779605871,4540476522907540297,17613409916429489911,843845209393448550,11094215215496446987,18170842742094066419,2304942947462504631,62971]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_2 : List (List Nat) := [[w93,w4,w2,w8,w10],[w3,w4,w2,w202,w8,w94,w10],[w3,w4,w2,w8,w94,w10,w32],[w153,w3,w4,w2,w8,w94,w10],[w153,w3,w4,w2,w8,w10,w105],[w3,w4,w2,w256,w8,w10],[w120,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w257,w10],[w3,w258,w4,w2,w8,w10],[w3,w4,w2,w202,w8,w83,w10],[w3,w4,w2,w8,w83,w10,w32],[w153,w3,w4,w2,w8,w83,w10],[w153,w3,w4,w2,w8,w10,w14],[w3,w4,w2,w141,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_2 : LevelN true s27_T 6 s27_d_6_2 := levelStep_fast (nl := 110) (nx := s27_x_5) (decHints s27_P 243 [17955757112049194464,17307298789707194274,10075393079482142674,237694965792506877,15705652996787351055,17508525041953819440,17510048450717810463,12651196237533791937,16146552554313154704,16156269360192893617,12913583752907277153,432435655568547842,10923330379042467334,90423837076873335,16156216614598425248,7435447657999516513,798449952539155971,1447012218208076351,5401341256006642421,10774002569903692528,12889655352453673365,36557890]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_3 : List (List Nat) := [[w151,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w12,w10],[w3,w4,w259,w2,w8,w10],[w3,w4,w2,w202,w8,w208,w10],[w3,w4,w2,w202,w8,w248,w10],[w153,w3,w4,w2,w202,w10],[w3,w4,w2,w202,w8,w32],[w3,w4,w2,w202,w32],[w3,w4,w2,w8,w10,w32,w126],[w3,w4,w2,w8,w10,w32,w112],[w153,w3,w4,w2,w8,w32],[w153,w149,w4,w2,w8,w10],[w206,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_3 : LevelN true s27_T 6 s27_d_6_3 := levelStep_fast (nl := 110) (nx := s27_x_5) (decHints s27_P 292 [7208888700590315925,1202656079491705668,6437146555537494283,4688300214985626969,6438269944913269057,4950031104622993461,797496073340891617,3143786032142093073,7197317302355967792,12456331701508516139,4539900763294534954,15790743660441695159,4286154966568334050,15048691132295642075,11348010560759998384,13419376636539689787,13464357700082811891,3430327497283818493,17364384019612311409,2471666658335201715,2987589963424429810,8009254335778047855,8008050734650271481,17429747436261398268,13483259548370121350,17653635188348615855,4602025509004767915,11671847766846192552,12375381306999062459,12300544078830194603,750263226154]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6_4 : List (List Nat) := [[w153,w3,w4,w173,w2,w8,w10],[w153,w3,w173,w2,w8,w10],[w3,w173,w2,w8,w10],[w153,w3,w260,w2,w8,w10],[w153,w3,w4,w2,w154,w8,w10],[w153,w3,w4,w154,w8,w10],[w3,w4,w154,w8,w10],[w153,w3,w4,w261,w8,w10],[w153,w219,w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_6_4 : LevelN true s27_T 6 s27_d_6_4 := levelStep_fast (nl := 110) (nx := s27_x_5) (decHints s27_P 179 [3418777797970532086,1091578609003122935,154446963891676913,2171403501736767008,2742957221423818208,17753719717140762870,2451694804537571105,12832990366915886959,17635092638352697122,13773508640985123830,18424829384041682673,15056306709147093767,1721815494746318431,18107842909087707182,7132944671241821714,14708756575434036466,5704286576227066239,17447671681577072125,13039577516399116261,49478431]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_d_6 : List (List Nat) := ((s27_d_6_0 ++ s27_d_6_1) ++ (s27_d_6_2 ++ (s27_d_6_3 ++ s27_d_6_4)))
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := (LevelN_append (LevelN_append s27_l_6_0 s27_l_6_1) (LevelN_append s27_l_6_2 (LevelN_append s27_l_6_3 s27_l_6_4)))
def s27_x_6 := toC16 s27_d_6
theorem s27_n_6 : 52 = s27_d_6.length := rfl
def s27_d_7_0 : List (List Nat) := [[w3,w4,w2,w196,w8,w10],[w3,w4,w196,w8,w10],[w17,w3,w4,w8,w10],[w3,w4,w2,w8,w94,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_0 : LevelN true s27_T 7 s27_d_7_0 := levelStep_fast (nl := 52) (nx := s27_x_6) (decHints s27_P 199 [1766616429056197091,5635666250815805643,4891756794289075012,1244191158469673284,1233917105774072172,4188133527621014559,14065924292076910622,10588380758401822259,3417542023653176561,10660551786957577805,6789057654832993271,16154445106954214525,12830510103028244721,10416826560828018437,4324356533693821455,1172026817028229091,6677796130247413824,31885858111551]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_1 : List (List Nat) := [[w27,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w83,w10],[w58,w3,w4,w2,w8,w10],[w3,w4,w2,w202,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_1 : LevelN true s27_T 7 s27_d_7_1 := levelStep_fast (nl := 52) (nx := s27_x_6) (decHints s27_P 254 [289079070020374528,59092153782239489,17861823807822710000,496379057470840801,2184776187659879139,10453295988227707364,1174037300142948837,4485667712367005971,1103650481917662273,1085666710825951484,1229503679608466969,17370739940398088515,4905624943494030675,4702954601782226980,13751937939250889006,15675884237005305522,10063503205277941470,9037364756153601005,5488491783700804395,1100771856827462187,12856458581731732250,3435889239540847862,1089888448569050097,77739]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7_2 : List (List Nat) := [[w3,w4,w2,w8,w10,w32],[w153,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_7_2 : LevelN true s27_T 7 s27_d_7_2 := levelStep_fast (nl := 52) (nx := s27_x_6) (decHints s27_P 165 [13891084937500144103,10884117332149453424,14535240533021232140,11328567243436436601,17992614714423649136,2637726330391796612,9163648768490331169,16945882879667748642,431992409357393590,17726960814406250294,5699111565082178308,3376308994226303275,16944489448562101437,7871560884868267702,2761258691174387894,2357369470419603211,21382473943527666]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_d_7 : List (List Nat) := (s27_d_7_0 ++ (s27_d_7_1 ++ s27_d_7_2))
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := (LevelN_append s27_l_7_0 (LevelN_append s27_l_7_1 s27_l_7_2))
def s27_x_7 := toC16 s27_d_7
theorem s27_n_7 : 10 = s27_d_7.length := rfl
def s27_d_8 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 10) (nx := s27_x_7) (decHints s27_P 28 [2032283706299465193,3189626728525021427,25980893851896020]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def s28_T : Nat := 18068717411758045888
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [64,128,2048,4096]
def s28_QM : List Nat := [4,8,16,32,256]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 31 4 5 32 33825 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w3,w4,w2,w8]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 18442315245166806016
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,16,20),(3,2,10),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (6148914691236517205,4,[1,2,4,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
def s29_Z : List SliceD := [(6148914691236517205,4,[1,2,4,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[10,14,22,24,26,27],[2,6,8,11,12,18])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [1024,16384,4194304,16777216,67108864,134217728]
def s29_QM : List Nat := [4,64,256,2048,4096,262144]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 63 6 6 64 1090785345 68719476735 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0]]
def s29_d_4 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 2260584310822090100
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (3674993371882992384,4,[2,4,0],true) := mkSlice (w := 8) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s30_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (93823560602965,5,[1,2,3],false) := mkSlice (w := 0) s30_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s30_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (18374966859414961920,6,[4,1,0,2],true) := mkSlice (w := 8) s30_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s30_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s30_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (17361641481138401520,4,[3,4,0,1],true) := mkSlice (w := 4) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s30_B s9_B s9_L (by decide +kernel)
def s30_Z : List SliceD := [(3674993371882992384,4,[2,4,0],true),(14355442858917939,4,[0,2,4],false),(93823560602965,5,[1,2,3],false),(47851476196393130,4,[1,2,4],false),(18374966859414961920,6,[4,1,0,2],true),(6148914691236517205,6,[1,2,3,4],false),(71777214294589695,6,[0,1,2,4],false),(14757395258967641292,4,[4,3,2,0],true),(17361641481138401520,4,[3,4,0,1],true),(12249977906276641280,4,[1,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(3,0,1)]),(2,[]),(3,[]),(4,[(3,2,3),(1,4,0)]),(2,[(1,0,1)]),(5,[]),(4,[]),(5,[(3,0,1),(3,4,2)]),(6,[]),(4,[(3,1,3)]),(2,[(3,0,1),(3,3,2)]),(3,[(3,0,1)]),(2,[(0,0,1)]),(5,[(3,0,1),(1,4,2)]),(7,[]),(6,[(1,1,3),(1,2,3)]),(5,[(2,0,1)]),(5,[(3,0,1)]),(3,[(0,0,1)]),(8,[]),(5,[(1,0,1)]),(2,[(2,0,1)]),(4,[(1,2,3)]),(4,[(3,2,3)]),(5,[(0,0,1),(1,0,1)]),(4,[(3,0,3)]),(6,[(2,2,3)]),(9,[]),(2,[(3,0,1),(1,3,2)]),(6,[(1,1,3)]),(4,[(1,0,3)]),(6,[(1,2,3)]),(4,[(1,0,3),(2,4,1)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,4,5,6,8,10,12,13,16,17,19,20,22,25,26,27,28],[0,1,3,7,9,11,14,15,21,23,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,16,32,64,256,1024,4096,8192,65536,131072,524288,1048576,4194304,33554432,67108864,134217728,268435456]
def s30_QM : List Nat := [1,2,8,128,512,2048,16384,32768,2097152,8388608,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 35 35 8191 17 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,268468228]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0,3,7,4,2,8,10,16,1,6,14,21,19,22,13,23],[27,28,79,35,36,38,18,53,60,37,57,64,78,32,33,11],[41,42,43,44,61,66,71,80,5,9,39,17,40,20,45,46],[47,48,52,56,68,69,72,82,83,88,93,12,49,50,51,54],[55,59,62,65,67,74,76,31,81,84,85,86,87,89,91,15],[25,58,63,70,73,29,75,77,90,24,26,30,34,92,94,95],[96,97,98]]
def s30_d_4 : List (List Nat) := [[w17,w3,w262,w8,w87],[w263,w17,w3,w8,w87],[w3,w264,w2,w196,w10],[w3,w265,w2,w8,w266],[w267,w4,w2,w8,w266],[w268,w3,w4,w269,w8],[w3,w270,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 7 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w3,w1,w2,w8,w266],[w17,w3,w2,w8,w87],[w3,w4,w262,w2,w8,w87],[w3,w4,w2,w8,w87,w271],[w272,w3,w4,w2,w8,w87],[w263,w3,w4,w2,w8,w87],[w17,w273,w3,w2,w8,w10],[w3,w4,w2,w22,w8,w266],[w3,w274,w275,w2,w8,w10],[w3,w274,w4,w2,w8,w276],[w3,w4,w2,w196,w8,w276],[w277,w3,w4,w2,w8,w276],[w17,w3,w4,w2,w8,w276],[w3,w278,w4,w2,w8,w276],[w3,w4,w2,w8,w276,w279],[w280,w3,w4,w2,w8,w276]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 38 [10059787301803819008,9267141400355410753,1086425898671169]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w281,w3,w4,w2,w8,w276],[w82,w3,w4,w2,w8,w266],[w17,w3,w2,w196,w25,w10],[w17,w3,w4,w264,w2,w10],[w3,w4,w264,w2,w10],[w282,w26,w4,w2,w196,w10],[w17,w26,w3,w2,w196,w10],[w17,w283,w3,w4,w2,w10],[w283,w3,w4,w2,w10],[w3,w4,w2,w8,w266,w14],[w15,w3,w4,w2,w8,w266],[w3,w4,w2,w8,w266,w284],[w285,w3,w4,w2,w8,w266],[w3,w4,w269,w2,w8,w266],[w286,w3,w4,w2,w8,w266],[w287,w3,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 43 [7354032858595398620,4261445385744986188,18204301384113411462,34494483130]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_2 : List (List Nat) := [[w218,w3,w274,w2,w8,w10],[w3,w274,w2,w8,w105,w14],[w3,w274,w265,w2,w8,w10],[w3,w4,w2,w196,w8,w288],[w218,w17,w3,w2,w8,w10],[w17,w3,w2,w8,w10,w289],[w17,w287,w3,w2,w8,w10],[w3,w4,w2,w290,w10,w291],[w17,w292,w3,w4,w2,w10],[w3,w4,w293,w2,w10,w291],[w17,w3,w4,w294,w2,w10],[w15,w3,w4,w2,w8,w291],[w286,w3,w4,w2,w8,w14],[w17,w3,w2,w8,w105,w14],[w17,w295,w3,w2,w8,w10],[w3,w103,w2,w8,w105,w14]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_2 : LevelN true s30_T 5 s30_d_5_2 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 23 [8089014033870731956,2829086670318640]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_3 : List (List Nat) := [[w110,w3,w2,w8,w105,w14],[w3,w4,w269,w2,w8,w14],[w3,w4,w269,w8,w105,w14],[w3,w4,w269,w8,w14],[w296,w3,w4,w8,w105,w14],[w3,w4,w265,w2,w8,w14],[w297,w3,w265,w2,w8,w10],[w15,w267,w4,w2,w8,w10],[w286,w3,w298,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_3 : LevelN true s30_T 5 s30_d_5_3 := levelStep_fast (nl := 7) (nx := s30_x_4) (decHints s30_P 10 [6677532732439831565]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := ((s30_d_5_0 ++ s30_d_5_1) ++ (s30_d_5_2 ++ s30_d_5_3))
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append (LevelN_append s30_l_5_0 s30_l_5_1) (LevelN_append s30_l_5_2 s30_l_5_3))
def s30_x_5 := toC16 s30_d_5
theorem s30_n_5 : 57 = s30_d_5.length := rfl
def s30_d_6_0 : List (List Nat) := [[w3,w274,w1,w2,w8,w10],[w17,w3,w1,w2,w8,w10],[w3,w4,w299,w2,w8,w10],[w95,w3,w4,w2,w8,w10],[w3,w4,w2,w300,w8,w10],[w3,w301,w4,w2,w8,w10],[w3,w4,w2,w8,w87],[w17,w21,w3,w2,w8,w10],[w3,w274,w4,w2,w22,w8,w10],[w17,w3,w4,w2,w22,w8,w10],[w302,w3,w4,w2,w8,w10],[w3,w4,w275,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 57) (nx := s30_x_5) (decHints s30_P 272 [10061071304565456930,2428481067297746176,19205650674463666,163255533975575323,1962064695775060738,2306593095633954134,5815883454140787632,801131708292686677,12838402764060167031,144690361551301410,2420990830658456322,9009514256904731,288252647277155590,1288200115299803392,2162255357990264862,800238066072690780,1639787108822106592,1953190302212661293,7364886730964478770,12989279313308881985,8949128422260155058,115147821446865719]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w3,w4,w2,w8,w276],[w82,w3,w274,w4,w2,w8,w10],[w82,w3,w4,w2,w196,w8,w10],[w277,w82,w3,w4,w2,w8,w10],[w17,w82,w3,w4,w2,w8,w10],[w3,w4,w2,w196,w25,w10],[w17,w3,w4,w2,w25,w10],[w26,w3,w4,w2,w196,w10],[w17,w26,w3,w4,w2,w10],[w17,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w266],[w3,w4,w2,w8,w266]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 57) (nx := s30_x_5) (decHints s30_P 241 [2176880001243156449,16221459047905300333,4218755481199451697,15227218692534900690,519355567251240116,14636138805517296733,1955012008685210800,17312106713805795867,914232580236394832,2500228446688248862,12808149930020614699,9660087195072532495,1153695226240116328,18086932967438942532,432353405524132992,1945584812834587989,3611508671839854704,1921292915067510834,39158030287364116,12038025244638342304,16188206294071379743,1]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w3,w274,w2,w196,w8,w10],[w3,w274,w2,w8,w10,w105],[w3,w274,w4,w2,w8,w10,w14],[w15,w3,w274,w4,w2,w8,w10],[w282,w3,w4,w2,w196,w8,w10],[w17,w3,w2,w196,w8,w10],[w15,w3,w4,w2,w196,w8,w10],[w3,w4,w2,w8,w10,w128],[w218,w3,w4,w2,w196,w8,w10],[w218,w3,w4,w2,w8,w10],[w3,w4,w2,w196,w8,w10],[w3,w4,w2,w8,w10,w289],[w277,w17,w3,w2,w8,w10],[w15,w277,w3,w4,w2,w8,w10],[w17,w3,w303,w4,w2,w8,w10],[w17,w3,w4,w2,w290,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 57) (nx := s30_x_5) (decHints s30_P 228 [794612667474034463,16897517419523989676,12237599674534462465,52306094694861579,10961516972123177226,12949944726764180147,2203592581568249011,6221283867732185746,1245547220979925369,13587634513287405824,12106388250102679,9230568775693135984,72070582861187915,24301453662269617,342281269262717424,1975773570061437904,2267562666777780003,11598845468195692410,8205682430607557367,0]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_3 : List (List Nat) := [[w17,w3,w4,w293,w2,w10],[w17,w3,w4,w2,w8,w10,w291],[w3,w4,w2,w8,w10,w291],[w286,w3,w4,w2,w8,w10],[w17,w3,w2,w8,w10,w105],[w122,w17,w3,w2,w8,w10],[w17,w3,w4,w2,w8,w10,w14],[w15,w17,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w105,w14],[w3,w4,w269,w2,w8,w10,w105],[w3,w4,w269,w2,w8,w10],[w296,w3,w4,w2,w8,w10,w105],[w296,w3,w4,w2,w8,w10],[w3,w4,w2,w304,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_3 : LevelN true s30_T 6 s30_d_6_3 := levelStep_fast (nl := 57) (nx := s30_x_5) (decHints s30_P 287 [67559494249100268,14450959954780060431,1678452470163441412,4724635833993150583,5127143002506068420,7445953673742656579,9761552485586232438,14115426129016200207,12703826814243141452,78821918492597760,90209201637540548,14744061777708167281,18307094057384480013,986307087261769712,12069382066571118512,7239379175308731178,18077714573763024469,8151367997425035777,10880891386484372263,5408824690260398262,10563556911783283486,12686657814161035410,7196738848374272]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_4 : List (List Nat) := [[w3,w4,w305,w2,w8,w10],[w3,w103,w4,w2,w8,w10,w14],[w110,w3,w4,w2,w8,w10,w14],[w110,w3,w4,w2,w8,w10],[w15,w3,w4,w2,w8,w14],[w297,w15,w3,w4,w2,w8,w10],[w15,w3,w4,w265,w2,w8,w10],[w3,w4,w265,w2,w8,w10],[w286,w15,w3,w4,w2,w8,w10],[w15,w3,w298,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_4 : LevelN true s30_T 6 s30_d_6_4 := levelStep_fast (nl := 57) (nx := s30_x_5) (decHints s30_P 128 [3314932176256123396,4745461399495468374,9065881374698769357,6158110711242572299,17801449375541585525,16222495255139795986,17079657427071779905,7203645659124370,15127765771391227233,683194705880243105,799]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := ((s30_d_6_0 ++ s30_d_6_1) ++ (s30_d_6_2 ++ (s30_d_6_3 ++ s30_d_6_4)))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append (LevelN_append s30_l_6_0 s30_l_6_1) (LevelN_append s30_l_6_2 (LevelN_append s30_l_6_3 s30_l_6_4)))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 64 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w3,w4,w1,w2,w8,w10],[w21,w3,w4,w2,w8,w10],[w3,w4,w2,w22,w8,w10],[w82,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 64) (nx := s30_x_6) (decHints s30_P 179 [8104422066241012706,12336272743859347611,37684010042812467,70931702217858584,1157730790025855440,14042485459920347484,9089918941947567622,4089462765031404067,2458422114272686896,1600243749481422386,2450859028833776286,6706723057164432946,7863884793703703521,3594187182264348943,385310]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w3,w4,w2,w25,w10],[w26,w3,w4,w2,w10],[w3,w274,w4,w2,w8,w10],[w3,w4,w2,w196,w8,w10],[w277,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 64) (nx := s30_x_6) (decHints s30_P 214 [2187817569944229858,7084758500825256417,6779341873946944190,14555643555723882528,10173070715006250407,2304435704665493600,15825092802121899526,3130811699102000352,12930444831925252784,4681500403311255330,896222987350620459,576470678744647895,9585074569571514752,9264355066027733398,6966274784737034752,9363001655581234432,2376687548557692928,14114364499980681952,135120895387344395]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_2 : List (List Nat) := [[w17,w3,w4,w2,w8,w10],[w3,w4,w2,w8,w10,w105],[w122,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_2 : LevelN true s30_T 7 s30_d_7_2 := levelStep_fast (nl := 64) (nx := s30_x_6) (decHints s30_P 186 [15044030134876238363,17892895469259456522,4739970416864683697,1984991686462912257,4734707629086061327,5476583855277212699,9225708226256831680,431800757370343668,555921716200739090,3319186031231634447,1144179364377755656,2166546988953742463,3319733541874978920,152840975973093650,16142024834468349190,2162027992396467394,1505]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_3 : List (List Nat) := [[w3,w4,w2,w8,w10,w14],[w15,w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_3 : LevelN true s30_T 7 s30_d_7_3 := levelStep_fast (nl := 64) (nx := s30_x_6) (decHints s30_P 99 [836562464502988769,15065599320248880907,17297107957311279389,2166427961484521265,3197754795956298237,17308162597624729877,1227001222447574850,18236881756942460593,13608708259860979681,6582973057306310070,335541244267]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := ((s30_d_7_0 ++ s30_d_7_1) ++ (s30_d_7_2 ++ s30_d_7_3))
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append (LevelN_append s30_l_7_0 s30_l_7_1) (LevelN_append s30_l_7_2 s30_l_7_3))
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 14 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w3,w4,w2,w8,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 14) (nx := s30_x_7) (decHints s30_P 42 [18181782862701471922,10123085205118000482,15088560774027765078,1448482517]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def stop_T : Nat := 375775690405773310
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,1,17),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (56294136361779,6,[3,5,0,2],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (3689348814741910323,8,[4,0,3,2,5],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (12297829382473034410,6,[1,3,4,5],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2459565876494606882,3,[5,3,4],true) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297641735351828480,4,[3,5,1],false) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (23925738098196565,6,[4,1,2,5],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829381041378645,7,[0,3,4,1,2],false) := mkEqSlice (src := 0) (dst := 5) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (6148914691236517205,8,[2,5,4,3,1],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (93823560602965,6,[2,3,5,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (6148820867675914240,6,[2,5,1,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (17361641481138401520,7,[1,0,4,3,5],true) := mkSlice (w := 4) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,5,3,2,1],false) := mkSlice (w := 16) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],true) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,4,3,5,1],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (16557098929935,6,[0,3,5,1],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (71777214294589695,9,[4,0,2,1,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,3,0,5],true) := mkSlice (w := 20) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (71776119077928960,7,[0,2,1,5],false) := mkSlice (w := 16) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16711935,4,[4,0,2,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (723401728380766730,6,[1,3,4,5],true) := mkSlice (w := 1) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (11574427654092267680,6,[1,3,4,5],true) := mkSlice (w := 5) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18374966859414961920,5,[1,4,2,0,5],true) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (858993459,4,[4,0,2,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (252645135,4,[4,0,3,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (12297735558912431445,9,[0,3,5,2,1],false) := mkEqSlice (src := 0) (dst := 4) stop_B s30_B s30_L (by decide +kernel)
def stop_Z : List SliceD := [(56294136361779,6,[3,5,0,2],false),(3689348814741910323,8,[4,0,3,2,5],false),(12297829382473034410,6,[1,3,4,5],true),(2459565876494606882,3,[5,3,4],true),(12297641735351828480,4,[3,5,1],false),(23925738098196565,6,[4,1,2,5],false),(12297829381041378645,7,[0,3,4,1,2],false),(6148914691236517205,8,[2,5,4,3,1],false),(93823560602965,6,[2,3,5,1],false),(6148820867675914240,6,[2,5,1,3],false),(17361641481138401520,7,[1,0,4,3,5],true),(18446462603027742720,9,[0,5,3,2,1],false),(67555025218437360,5,[0,1,5,4],true),(1085102592571150095,9,[0,4,3,5,1],false),(16557098929935,6,[0,3,5,1],false),(71777214294589695,9,[4,0,2,1,5],false),(17361376567555522560,5,[1,3,0,5],true),(71776119077928960,7,[0,2,1,5],false),(16711935,4,[4,0,2,1],false),(723401728380766730,6,[1,3,4,5],true),(11574427654092267680,6,[1,3,4,5],true),(18374966859414961920,5,[1,4,2,0,5],true),(858993459,4,[4,0,2,3],false),(252645135,4,[4,0,3,1],false),(12297735558912431445,9,[0,3,5,2,1],false)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3),(0,0,1)]),(1,[(1,1,3),(1,1,4)]),(2,[]),(2,[(1,0,3),(2,4,1)]),(2,[(1,0,3),(0,4,1)]),(2,[(0,1,3)]),(3,[]),(4,[]),(2,[(3,1,3)]),(5,[(2,2,3),(0,0,2)]),(6,[(3,0,4),(1,5,3)]),(6,[(3,0,4),(1,5,1)]),(5,[(2,2,3),(3,4,1)]),(7,[(3,1,4),(3,5,0)]),(5,[(2,1,3)]),(7,[(3,1,4),(1,5,3)]),(8,[(3,2,3),(1,4,1)]),(2,[(2,1,3)]),(8,[(3,2,3),(3,4,1)]),(0,[(1,2,3)]),(1,[(1,1,3),(2,1,4)]),(8,[(1,2,3)]),(7,[]),(2,[(1,0,3)]),(0,[(1,2,3),(3,1,2)]),(0,[(1,2,3),(1,0,1)]),(0,[(3,0,1),(1,2,3)]),(9,[(3,1,2)]),(8,[(3,2,3)]),(7,[(1,3,4),(0,5,1)]),(9,[(0,1,2)]),(2,[(3,0,1)]),(2,[(1,0,1)]),(5,[(3,1,3)]),(9,[(2,1,2),(1,2,3)]),(10,[(1,0,4),(2,5,3)]),(1,[(1,1,3)]),(11,[(1,0,3)]),(10,[]),(12,[]),(13,[]),(5,[(3,1,3),(3,4,2)]),(5,[(3,1,2),(1,4,3)]),(5,[(2,1,3),(3,4,2)]),(5,[(3,1,2),(3,4,3)]),(2,[(3,0,3)]),(8,[(0,0,2),(1,4,3)]),(2,[(3,0,3),(1,4,2)]),(14,[]),(15,[(1,1,2)]),(6,[(3,3,4),(1,5,0)]),(7,[(2,0,1),(1,5,4)]),(2,[(1,1,3)]),(5,[(1,1,3)]),(1,[(1,1,3),(0,2,4)]),(8,[(0,0,2),(1,2,3)]),(8,[(2,0,2),(1,2,3)]),(5,[(0,0,2)]),(7,[(2,0,1),(1,5,3)]),(5,[(0,1,3),(1,1,3)]),(9,[(2,1,2)]),(0,[(1,2,3),(1,1,2)]),(2,[(3,0,3),(3,4,2)]),(16,[]),(5,[(3,1,3),(1,4,0)]),(8,[(3,1,2),(1,4,3)]),(8,[(2,2,3)]),(9,[(2,0,1),(1,4,3)]),(8,[(2,0,2),(1,4,1)]),(8,[(3,1,2),(3,4,0)]),(5,[(0,2,3)]),(8,[(2,0,2),(1,4,3)]),(9,[(2,0,1),(3,4,3)]),(8,[(2,0,2),(3,4,1)]),(5,[(2,2,3),(1,4,1)]),(9,[(2,0,1),(1,4,2)]),(5,[(2,2,3)]),(15,[]),(0,[(0,0,1)]),(17,[(0,2,3),(1,2,3)]),(1,[(2,0,4),(2,2,4)]),(18,[]),(10,[(3,0,4),(3,5,2)]),(11,[]),(19,[(3,0,3),(3,4,2)]),(1,[(2,1,4),(1,5,2)]),(19,[(3,1,3)]),(20,[(3,1,3)]),(9,[(3,1,2),(1,4,3)]),(15,[(1,1,3),(2,5,4)]),(11,[(1,0,3),(1,0,1)]),(8,[]),(5,[(3,1,2)]),(7,[(0,0,1),(2,5,4)]),(7,[(2,0,4),(1,5,1)]),(7,[(2,0,1),(2,5,4)]),(7,[(2,0,4),(3,5,1)]),(9,[(2,0,2),(1,2,3)]),(7,[(2,0,4),(1,1,4)]),(7,[(0,0,1),(2,0,4)]),(7,[(1,1,4),(2,1,4)]),(13,[(2,3,4),(1,3,4)]),(7,[(0,0,1),(1,1,4)]),(15,[(1,1,2),(1,3,4)]),(7,[(1,1,4),(2,0,1)]),(7,[(1,1,4),(0,5,0)]),(7,[(2,1,4),(3,5,0)]),(5,[(3,1,3),(3,4,0)]),(14,[(2,2,3)]),(7,[(0,0,2),(2,1,4)]),(8,[(0,0,2)]),(7,[(0,0,1),(2,1,4)]),(8,[(2,0,2)]),(7,[(2,1,4),(2,0,1)]),(11,[(1,1,2),(1,0,3)]),(11,[(2,1,2),(1,0,3)]),(8,[(3,1,2)]),(7,[(0,0,1),(1,5,4)]),(7,[(0,0,1),(2,0,1)]),(7,[(0,0,1),(2,1,3)]),(7,[(2,0,1),(2,5,3)]),(5,[(0,1,3)]),(7,[(2,1,3),(2,0,1)]),(1,[(2,1,4)]),(0,[]),(11,[(2,1,4),(1,1,4)]),(1,[]),(19,[(1,0,3)]),(20,[]),(1,[(2,0,4),(2,1,4)]),(11,[(1,0,3),(2,1,4)]),(19,[(3,0,3)]),(19,[]),(1,[(3,1,4)]),(11,[(1,2,4),(1,1,4)]),(21,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(22,[]),(23,[]),(14,[(1,2,3)]),(11,[(2,1,4),(1,5,0)]),(1,[(1,1,4),(2,0,4)]),(10,[(3,0,4)]),(17,[(3,2,3),(1,4,0)]),(11,[(0,1,3),(2,5,4)]),(1,[(3,1,3),(2,0,4)]),(11,[(1,0,4),(1,0,3)]),(24,[(1,0,3)]),(15,[(1,1,3),(1,1,2)]),(1,[(0,1,4)]),(15,[(1,1,3),(0,5,4)]),(11,[(1,0,4),(0,5,1)]),(7,[(2,1,4)]),(7,[(3,1,4)]),(7,[(1,1,4)]),(15,[(1,1,2),(1,1,4)]),(7,[(2,0,4)]),(11,[(1,1,4),(3,0,3)]),(13,[(1,3,4)]),(11,[(1,1,4),(1,0,3)]),(15,[(1,1,2),(3,3,4)]),(7,[(0,0,1)]),(7,[(2,0,1)]),(15,[(1,1,4),(1,3,4)]),(1,[(1,1,4)]),(15,[(1,1,4),(3,3,4)]),(11,[(1,0,1),(2,1,4)]),(7,[(0,1,4)]),(15,[(1,1,4),(2,5,3)]),(15,[(3,1,4),(1,5,3)]),(11,[(3,0,1),(1,5,4)]),(15,[(1,3,4),(3,1,4)]),(11,[(3,0,1)]),(11,[(1,0,1),(1,5,4)]),(11,[(1,1,4),(2,5,0)]),(15,[(1,3,4),(3,3,4)]),(11,[(3,0,1),(2,5,4)]),(17,[(3,2,3)]),(15,[(3,3,4),(3,5,0)]),(15,[(1,1,3)]),(24,[]),(15,[(1,1,4)]),(15,[(3,1,4)]),(15,[(1,3,4)]),(11,[(1,1,4)]),(13,[(2,3,4)]),(15,[(3,3,4)]),(11,[(2,1,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,4,8,13,14,15,18,19,20,22,23,24,28,30,31,32,33,38,39,40,42,48,49,50,52,56,58],[0,16,17,29,41,43,44,45,46,47,51,54,57,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,16,256,8192,16384,32768,262144,524288,1048576,4194304,8388608,16777216,268435456,1073741824,2147483648,4294967296,8589934592,274877906944,549755813888,1099511627776,4398046511104,281474976710656,562949953421312,1125899906842624,4503599627370496,72057594037927936,288230376151711744]
def stop_QM : List Nat := [1,65536,131072,536870912,2199023255552,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,2251799813685248,18014398509481984,144115188075855872,1152921504606846976]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 189 189 16383 29 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524,18015498088222720,1125968630513920,4295229456]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,70368744177663]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[2,38,22,8,36,23,132,6,21,126,45,24,19,1,49,28],[14,81,33,37,20,52,39,40,153,155,91,60,32,27,5,66],[124,101,127,77,63,103,133,131,57,83,48,58,100,108,159,15],[30,70,53,86,158,128,156,165,16,93,95,147,85,90,130,150],[139,67,68,92,161,35,61,62,3,76,125,245,107,121,51,110],[112,123,138,149,183,210,218,225,237,238,271,282,283,89,189,9],[197,17,201,202,224,229,274,84,140,191,192,209,212,47,216,226],[244,273,284,82,170,184,190,193,194,198,199,204,207,211,241,243],[250,253,262,269,275,276,279,280,285,288,386,151,169,186,187,205],[208,43,46,213,214,219,222,223,231,235,56,249,251,254,259,264],[272,289,88,148,160,179,11,195,200,25,203,206,41,220,227,228],[232,233,55,246,248,252,255,257,258,263,265,266,71,74,290,99],[102,104,105,106,111,341,113,117,118,388,389,119,122,135,154,173],[176,182,7,12,196,18,26,31,215,217,230,234,236,247,256,260],[261,267,270,277,278,72,73,281,287,292,295,358,390,402,426,120],[450,460,152,162,163,164,166,171,172,178,221,239,240,242,268,286],[79,291,293,294,297,300,308,319,320,321,332]]
def stop_d_4 : List (List Nat) := [[w306,w307,w8,w10,w308],[w4,w309,w8,w310,w311],[w312,w22,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 3 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w313,w4,w307,w314,w10,w311],[w313,w4,w307,w315,w10,w311],[w313,w316,w307,w8,w10,w311],[w313,w317,w307,w8,w10,w311],[w313,w4,w307,w8,w10,w308],[w313,w318,w4,w307,w8,w10],[w313,w4,w22,w314,w10,w308],[w313,w318,w4,w22,w314,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 1 [815]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w313,w4,w319,w8,w10,w311],[w313,w4,w22,w315,w10,w308],[w313,w318,w4,w22,w315,w10],[w22,w8,w320,w10,w321,w308],[w322,w22,w8,w10,w311,w323],[w324,w322,w22,w8,w10,w311],[w4,w309,w8,w10,w311,w321],[w322,w4,w325,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [3018850527]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w326,w322,w22,w94,w10,w311],[w327,w322,w22,w8,w10,w311],[w322,w328,w22,w8,w10,w311],[w3,w329,w8,w330,w10,w308],[w326,w3,w4,w329,w330,w10],[w3,w4,w329,w8,w10,w331],[w3,w22,w8,w332,w10,w308],[w333,w3,w329,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [176171]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_3 : List (List Nat) := [[w334,w3,w22,w8,w10,w311],[w3,w329,w8,w94,w10,w335],[w336,w4,w329,w8,w10,w335],[w337,w3,w4,w329,w8,w10],[w91,w4,w22,w338,w10,w311],[w3,w339,w340,w8,w10,w311],[w3,w4,w340,w338,w10,w311],[w341,w4,w22,w338,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [1074658575]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_4 : List (List Nat) := [[w342,w4,w22,w338,w10,w311],[w336,w4,w22,w338,w10,w311],[w343,w4,w22,w338,w10,w311],[w3,w4,w329,w338,w10,w311],[w326,w302,w3,w329,w94,w10],[w302,w3,w329,w8,w10,w323],[w343,w302,w329,w8,w10,w308],[w91,w302,w329,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 5 [118296380]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_5 : List (List Nat) := [[w302,w336,w329,w8,w10,w308],[w341,w302,w329,w8,w10,w308],[w324,w302,w3,w329,w8,w10],[w302,w3,w329,w344,w10,w311],[w302,w3,w329,w8,w10,w345],[w302,w3,w329,w346,w10,w311],[w302,w3,w328,w329,w8,w10],[w22,w8,w320,w10,w308,w347]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 12 [18315866389153347487,13]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_6 : List (List Nat) := [[w348,w349,w22,w8,w311,w308],[w3,w350,w329,w8,w10,w308],[w3,w309,w8,w10,w311,w308],[w351,w3,w22,w8,w311,w308],[w3,w352,w22,w8,w320,w308],[w3,w4,w353,w352,w8,w311],[w354,w3,w329,w8,w10,w308],[w3,w339,w329,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_7 : List (List Nat) := [[w3,w4,w329,w355,w10,w308],[w356,w3,w329,w22,w8,w10],[w3,w357,w22,w8,w10,w308],[w358,w3,w329,w94,w10,w308],[w3,w359,w329,w8,w10,w308],[w358,w3,w4,w329,w10,w323],[w3,w4,w329,w338,w10,w308],[w3,w4,w340,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 1 [3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_8 : List (List Nat) := [[w3,w360,w22,w361,w10,w308],[w3,w22,w8,w362,w10,w308],[w363,w3,w364,w8,w10,w308],[w358,w3,w340,w94,w10,w311],[w348,w4,w309,w8,w10,w311],[w3,w350,w4,w365,w8,w311],[w366,w3,w350,w4,w8,w311],[w3,w349,w4,w309,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 0 []) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_9 : List (List Nat) := [[w3,w4,w309,w352,w8,w311],[w318,w3,w4,w329,w355,w10],[w358,w3,w4,w329,w367,w10],[w3,w4,w368,w352,w94,w311],[w3,w4,w352,w369,w8,w311],[w3,w4,w368,w352,w311,w370],[w371,w3,w22,w8,w10,w311],[w91,w339,w329,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 2 [2685269039]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_10 : List (List Nat) := [[w3,w4,w329,w355,w10,w370],[w91,w4,w329,w355,w10,w311],[w372,w4,w329,w355,w10,w311],[w336,w4,w329,w355,w10,w311],[w3,w4,w368,w329,w10,w370],[w358,w373,w3,w4,w329,w10],[w3,w339,w374,w8,w10,w311],[w3,w4,w374,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [191839087]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_11 : List (List Nat) := [[w3,w375,w22,w8,w10,w311],[w3,w4,w22,w376,w10,w311],[w3,w4,w22,w377,w10,w311],[w91,w339,w22,w355,w10,w311],[w91,w360,w22,w355,w10,w311],[w3,w4,w378,w355,w10,w311],[w3,w4,w364,w355,w10,w311],[w3,w4,w22,w355,w379,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 1 [3]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_12 : List (List Nat) := [[w91,w22,w355,w380,w10,w311],[w3,w4,w309,w355,w10,w311],[w381,w91,w22,w355,w10,w311],[w3,w4,w22,w382,w10,w311],[w326,w3,w4,w22,w362,w10],[w312,w3,w2,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 3) (nx := stop_x_4) (decHints stop_P 3 [237996531]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := (((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ ((stop_d_5_9 ++ stop_d_5_10) ++ (stop_d_5_11 ++ stop_d_5_12))))
set_option maxRecDepth 16384 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append (LevelN_append stop_l_5_9 stop_l_5_10) (LevelN_append stop_l_5_11 stop_l_5_12))))
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 102 = stop_d_5.length := by decide +kernel
def stop_d_6_0 : List (List Nat) := [[w313,w4,w307,w8,w10,w311],[w313,w4,w22,w8,w314,w10,w311],[w313,w4,w22,w314,w10,w311],[w383,w313,w4,w22,w8,w10,w311],[w313,w4,w22,w315,w10,w311],[w313,w4,w22,w8,w10,w311,w370],[w313,w326,w4,w22,w8,w10,w311],[w22,w8,w94,w10,w311,w321,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 62 [17523225568709771487,15275154349013008563,6582911558150212955,11513168626570223069,6582964084020282169,12246893583444950076,11504996883817024159,13899713478525969402,666178934515]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w318,w22,w8,w10,w311,w321,w308],[w322,w22,w8,w10,w311,w308],[w4,w22,w8,w10,w311,w321,w323],[w324,w4,w22,w8,w10,w311,w321],[w4,w22,w8,w367,w10,w311,w321],[w384,w4,w22,w8,w10,w311,w321],[w318,w4,w22,w8,w385,w311,w321],[w318,w349,w4,w22,w8,w311,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 40 [3110592110929848760,12878095305165366528,13400512759371625202,15063965377445695087,795873527651941279]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w386,w322,w4,w22,w8,w10,w311],[w322,w22,w8,w94,w10,w311],[w322,w4,w22,w8,w10,w311,w370],[w326,w322,w4,w22,w8,w10,w311],[w3,w22,w8,w330,w10,w311,w308],[w3,w4,w329,w8,w330,w10,w311],[w326,w3,w4,w22,w330,w10,w311],[w3,w4,w22,w8,w387,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 47 [34746499104443551,2017643950274972427,17849931502359096094,13092728479344439109,6194514320528446709,10034583191291916351,11]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w388,w3,w4,w22,w8,w10,w311],[w302,w3,w4,w364,w8,w10,w311],[w333,w3,w4,w364,w8,w10,w311],[w389,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w10,w311,w331],[w390,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w332,w10,w311],[w333,w3,w22,w8,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 27 [14659985467901014274,11671677526627522546,18139409541838730847,85827145508]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4 : List (List Nat) := [[w391,w333,w3,w22,w8,w10,w311],[w333,w3,w4,w329,w8,w10,w311],[w302,w3,w350,w4,w8,w10,w311],[w392,w3,w22,w393,w8,w10,w311],[w392,w3,w350,w4,w8,w10,w311],[w3,w4,w22,w8,w394,w10,w311],[w392,w3,w4,w22,w8,w395,w311],[w392,w3,w4,w396,w22,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 17 [6857329937572034143,6848844783262364327,2231]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5 : List (List Nat) := [[w392,w3,w22,w8,w10,w311,w308],[w391,w392,w3,w22,w8,w10,w311],[w3,w22,w8,w94,w10,w311,w335],[w3,w4,w329,w8,w10,w311,w335],[w3,w4,w329,w8,w10,w335],[w337,w3,w4,w22,w8,w10,w311],[w302,w3,w4,w340,w8,w10,w311],[w302,w3,w4,w22,w338,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 40 [1962242736106528536,17451694260220005879,8597679096488556505,18347389394986955583,856016]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_6 : List (List Nat) := [[w397,w3,w339,w22,w8,w10,w311],[w397,w3,w4,w340,w8,w10,w311],[w397,w3,w4,w22,w338,w10,w311],[w3,w4,w22,w8,w338,w10,w311],[w3,w4,w22,w338,w10,w311],[w397,w3,w4,w22,w398,w10,w311],[w397,w3,w22,w8,w94,w10,w311],[w397,w124,w3,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 35 [6315720898693243679,15055572837677986431,18235070467672178335,1126177395300962229,1098893658118132474,16000465338]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_7 : List (List Nat) := [[w397,w3,w4,w329,w8,w10,w311],[w3,w399,w22,w8,w10,w311,w308],[w3,w4,w22,w8,w400,w10,w311],[w302,w3,w364,w8,w94,w10,w311],[w302,w3,w329,w8,w94,w10,w311],[w326,w302,w3,w22,w94,w10,w311],[w302,w3,w22,w8,w10,w311,w323],[w327,w302,w3,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 20 [2059821260775854836,13975713854500118300,4277233]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_8 : List (List Nat) := [[w302,w3,w329,w8,w10,w311,w308],[w302,w3,w329,w8,w10,w308],[w302,w3,w340,w8,w10,w311,w308],[w324,w302,w3,w22,w8,w10,w311],[w3,w4,w329,w374,w8,w10,w311],[w302,w3,w329,w393,w8,w10,w311],[w401,w302,w3,w329,w8,w10,w311],[w124,w302,w3,w329,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 50 [6193651562930470741,361874511769964863,384448588223549343,6336658157680164191,8208865232757]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_9 : List (List Nat) := [[w302,w3,w4,w329,w8,w10,w308],[w391,w302,w3,w329,w8,w10,w311],[w302,w318,w3,w4,w329,w8,w10],[w302,w3,w4,w329,w8,w10,w370],[w326,w302,w3,w4,w329,w8,w10],[w402,w3,w4,w22,w8,w10,w311],[w302,w3,w4,w378,w8,w10,w311],[w403,w3,w4,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 32 [8597564447860978964,6847516502542012481,1138050286677591038,10]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_10 : List (List Nat) := [[w302,w3,w328,w22,w8,w10,w311],[w22,w8,w94,w10,w311,w308,w347],[w318,w22,w8,w10,w311,w308,w347],[w4,w22,w8,w10,w311,w347,w323],[w324,w4,w22,w8,w10,w311,w347],[w318,w348,w22,w8,w10,w311,w308],[w3,w350,w22,w8,w10,w311,w308],[w3,w22,w8,w367,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 22 [11212585921406721793,6622252085932694280,63604605010442287]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_11 : List (List Nat) := [[w384,w3,w22,w8,w10,w311,w308],[w318,w3,w22,w8,w385,w311,w308],[w318,w3,w349,w22,w8,w311,w308],[w318,w3,w352,w22,w8,w311,w308],[w404,w318,w3,w22,w8,w311,w308],[w318,w3,w329,w22,w8,w10,w308],[w363,w318,w3,w22,w8,w10,w308],[w3,w352,w22,w8,w94,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 19 [2273055255465787599,18311507566459882381,242120154636151]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_12 : List (List Nat) := [[w3,w4,w352,w22,w8,w311,w323],[w324,w3,w4,w352,w22,w8,w311],[w3,w405,w329,w22,w8,w10,w308],[w363,w3,w4,w329,w8,w10,w308],[w3,w406,w329,w22,w8,w10,w308],[w392,w3,w329,w22,w8,w10,w308],[w3,w329,w22,w8,w94,w10,w308],[w124,w3,w329,w22,w8,w10,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 19 [141088528696021696,1693320442317959249,7633223807663]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_13 : List (List Nat) := [[w358,w3,w4,w329,w8,w10,w308],[w397,w3,w4,w329,w8,w10,w308],[w3,w4,w329,w22,w8,w10,w323],[w324,w3,w4,w329,w22,w8,w10],[w3,w339,w22,w8,w10,w311,w308],[w3,w4,w22,w355,w10,w311,w308],[w363,w3,w405,w22,w8,w10,w308],[w363,w3,w4,w340,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 32 [17605685090522476863,15416104463852589334,15254243064486689295,12824898099184861680,5285874]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_14 : List (List Nat) := [[w363,w3,w339,w22,w8,w10,w308],[w363,w3,w360,w22,w8,w10,w308],[w363,w3,w4,w22,w355,w10,w308],[w363,w3,w4,w22,w361,w10,w308],[w363,w3,w22,w8,w94,w10,w308],[w363,w124,w3,w22,w8,w10,w308],[w363,w3,w4,w340,w8,w10,w308],[w363,w3,w4,w22,w8,w10,w323]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 14 [5706907310223652159,6011576183407558]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_15 : List (List Nat) := [[w363,w324,w3,w4,w22,w8,w10],[w3,w340,w22,w8,w94,w10,w311],[w124,w3,w340,w22,w8,w10,w311],[w3,w4,w22,w8,w407,w10,w311],[w408,w3,w4,w22,w8,w10,w311],[w358,w3,w4,w340,w8,w10,w311],[w3,w4,w22,w338,w10,w311,w308],[w348,w4,w22,w8,w367,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 14 [12611119969119959472,11599688342408515827]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_16 : List (List Nat) := [[w384,w348,w4,w22,w8,w10,w311],[w318,w348,w4,w22,w8,w385,w311],[w318,w348,w349,w4,w22,w8,w311],[w348,w349,w4,w22,w8,w311],[w318,w3,w22,w393,w8,w10,w311],[w392,w3,w4,w22,w8,w385,w311],[w392,w3,w349,w4,w22,w8,w311],[w3,w350,w4,w22,w8,w385,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 38 [12750476760538673243,1130668148347833355,18162930370079608779,17825014296329523153,8501037701633354787,237463116332844]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_17 : List (List Nat) := [[w3,w350,w349,w4,w22,w8,w311],[w318,w3,w350,w4,w329,w8,w10],[w3,w4,w22,w8,w409,w10,w311],[w410,w3,w4,w22,w8,w10,w311],[w3,w411,w350,w4,w22,w8,w311],[w412,w3,w350,w4,w22,w8,w311],[w391,w3,w350,w22,w8,w10,w311],[w3,w350,w4,w329,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 27 [16280973827390569483,17924256941428801282,12252926736928279350,925458]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_18 : List (List Nat) := [[w3,w349,w4,w22,w8,w367,w311],[w384,w3,w349,w4,w22,w8,w311],[w366,w318,w3,w4,w22,w8,w311],[w318,w3,w349,w4,w329,w22,w8],[w363,w318,w3,w349,w4,w22,w8],[w318,w3,w4,w22,w413,w8,w311],[w3,w4,w352,w22,w8,w367,w311],[w384,w3,w4,w352,w22,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 28 [17384139770157120527,17891606119009529792,13902813809018630080,3170732884058569743,1525746588]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_19 : List (List Nat) := [[w363,w318,w3,w4,w329,w8,w10],[w3,w4,w329,w22,w8,w367,w10],[w384,w3,w4,w329,w22,w8,w10],[w318,w3,w4,w329,w22,w8,w385],[w318,w3,w329,w22,w393,w8,w10],[w401,w318,w3,w329,w22,w8,w10],[w358,w318,w3,w4,w329,w8,w10],[w318,w3,w4,w22,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 20 [2589868983891031287,17353468857506831387,1962348384]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_20 : List (List Nat) := [[w363,w318,w3,w4,w22,w355,w10],[w363,w318,w3,w4,w22,w361,w10],[w363,w3,w4,w22,w8,w367,w10],[w363,w384,w3,w4,w22,w8,w10],[w363,w318,w3,w4,w22,w8,w385],[w326,w3,w4,w352,w22,w94,w311],[w3,w4,w352,w22,w8,w320,w311],[w327,w3,w4,w352,w22,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 16 [812603135456196431,862423063562731740]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_21 : List (List Nat) := [[w373,w3,w4,w352,w22,w8,w311],[w326,w3,w4,w352,w22,w311,w370],[w3,w4,w328,w352,w22,w8,w311],[w326,w3,w4,w368,w352,w8,w311],[w3,w4,w368,w352,w8,w311],[w354,w3,w4,w329,w8,w10,w311],[w3,w406,w22,w393,w8,w10,w311],[w3,w22,w393,w8,w94,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 36 [644369833873944719,2176416403201934067,17525961033939088431,8152692940950426637,4096168772855]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_22 : List (List Nat) := [[w124,w3,w22,w393,w8,w10,w311],[w3,w405,w22,w393,w8,w10,w311],[w3,w4,w22,w8,w414,w10,w311],[w415,w3,w4,w22,w8,w10,w311],[w3,w4,w329,w22,w344,w10,w311],[w401,w392,w3,w22,w8,w10,w311],[w416,w3,w4,w22,w94,w10,w311],[w3,w4,w357,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 17 [17822986297347170203,193438372232170346]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_23 : List (List Nat) := [[w417,w3,w4,w22,w8,w10,w311],[w358,w3,w4,w329,w94,w10,w311],[w326,w3,w4,w329,w22,w94,w10],[w3,w4,w22,w418,w8,w10,w311],[w3,w4,w419,w22,w8,w10,w311],[w3,w4,w359,w329,w8,w10,w311],[w3,w4,w329,w22,w8,w10,w345],[w3,w4,w329,w22,w8,w379,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 28 [15370671117917308511,8122440032020840950,5631045461608183]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_24 : List (List Nat) := [[w3,w4,w329,w22,w346,w10,w311],[w3,w4,w339,w329,w8,w10,w311],[w363,w3,w4,w329,w355,w10,w311],[w3,w4,w329,w8,w355,w10,w311],[w3,w4,w329,w355,w10,w311],[w420,w3,w4,w329,w8,w10,w311],[w363,w3,w4,w329,w361,w10,w311],[w363,w3,w4,w329,w8,w10,w370]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 46 [6051329160669788599,8859446353699518193,3699412364432962355,4259903110013761267,9579406835076260595,2737]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_25 : List (List Nat) := [[w363,w326,w3,w4,w329,w8,w10],[w416,w3,w4,w22,w421,w10,w311],[w358,w3,w4,w329,w421,w10,w311],[w326,w3,w4,w329,w22,w421,w10],[w422,w3,w4,w22,w8,w10,w311],[w326,w3,w4,w22,w421,w10,w311],[w3,w4,w368,w329,w8,w10,w311],[w416,w3,w4,w329,w22,w10,w370]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 18 [3617274145926218556,13258154993]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_26 : List (List Nat) := [[w3,w4,w423,w22,w8,w10,w311],[w416,w3,w4,w368,w8,w10,w311],[w416,w3,w4,w22,w10,w311,w370],[w358,w3,w4,w329,w10,w311,w370],[w358,w3,w4,w329,w10,w370],[w326,w3,w4,w329,w22,w10,w370],[w373,w3,w4,w329,w22,w8,w10],[w420,w3,w4,w329,w8,w10,w370]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 31 [4268113884234195744,48252538812476177,1397237069317862735,6525532975]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_27 : List (List Nat) := [[w3,w4,w328,w329,w22,w8,w10],[w326,w3,w4,w368,w329,w8,w10],[w363,w3,w4,w374,w8,w10,w311],[w363,w3,w4,w22,w424,w10,w311],[w425,w3,w339,w22,w8,w10,w311],[w425,w3,w4,w22,w355,w10,w311],[w425,w3,w4,w22,w361,w10,w311],[w3,w4,w339,w22,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 40 [5726805643008009712,8337141163789799209,17353241248249082655,17704713428988964772,992194549834796901,101675251]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_28 : List (List Nat) := [[w3,w4,w339,w22,w361,w10,w311],[w391,w3,w339,w22,w8,w10,w311],[w3,w4,w22,w8,w380,w10,w311],[w426,w3,w4,w22,w8,w10,w311],[w3,w427,w4,w339,w22,w8,w311],[w428,w3,w4,w339,w22,w8,w311],[w363,w3,w4,w22,w338,w10,w311],[w397,w3,w360,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 32 [3601384069524730511,1724916655044753743,13551062005557725963,14263532431067705528,12653937323135925519,8]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_29 : List (List Nat) := [[w397,w3,w4,w22,w355,w10,w311],[w397,w3,w4,w22,w361,w10,w311],[w3,w360,w4,w22,w355,w10,w311],[w3,w360,w4,w22,w361,w10,w311],[w363,w91,w360,w22,w8,w10,w311],[w420,w3,w4,w22,w355,w10,w311],[w363,w3,w4,w22,w355,w10,w370],[w3,w4,w22,w355,w94,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 30 [11165485309467554573,4362287866517844179,3420659611122382415,18879705825955616]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_30 : List (List Nat) := [[w124,w3,w4,w22,w355,w10,w311],[w429,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w355,w10,w311,w370],[w3,w430,w4,w22,w355,w10,w311],[w3,w4,w22,w355,w380,w10,w311],[w381,w3,w4,w22,w355,w10,w311],[w429,w3,w4,w22,w355,w10,w311],[w3,w405,w4,w22,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 32 [1081674213051396307,17730404767188878586,17802505916501544816,3678837226083504992,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_31 : List (List Nat) := [[w391,w3,w4,w22,w355,w10,w311],[w363,w3,w4,w378,w8,w10,w311],[w3,w4,w431,w22,w8,w10,w311],[w420,w3,w4,w378,w8,w10,w311],[w432,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w362,w10,w311],[w363,w3,w4,w364,w8,w10,w311],[w363,w326,w3,w4,w22,w94,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_31 : LevelN true stop_T 6 stop_d_6_31 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 33 [1108165124567281875,13475599292864409383,2806782742882895455,9159216570593341243,1041196795]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_32 : List (List Nat) := [[w433,w3,w4,w22,w8,w10,w311],[w434,w3,w4,w22,w8,w10,w311],[w363,w3,w4,w22,w8,w10,w345],[w363,w3,w4,w22,w8,w379,w10],[w363,w3,w4,w22,w346,w10,w311],[w363,w326,w3,w4,w22,w10,w370],[w363,w373,w3,w4,w22,w8,w10],[w363,w3,w4,w378,w8,w10,w370]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_32 : LevelN true stop_T 6 stop_d_6_32 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 21 [18208661291993904130,4339107221419080608,951]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_33 : List (List Nat) := [[w363,w3,w4,w328,w22,w8,w10],[w3,w2,w8,w435,w10,w311,w308],[w386,w3,w2,w8,w10,w311,w308],[w322,w3,w2,w8,w10,w311,w323],[w324,w322,w3,w2,w8,w10,w311],[w436,w3,w2,w94,w10,w311,w308],[w3,w2,w8,w320,w10,w308,w347],[w3,w348,w349,w2,w8,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_33 : LevelN true stop_T 6 stop_d_6_33 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 11 [9437063824875392496,2259960667609559471,13]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_34 : List (List Nat) := [[w3,w349,w2,w8,w311,w308,w323],[w437,w3,w349,w4,w2,w8,w311],[w3,w350,w349,w4,w2,w8,w311],[w366,w318,w3,w4,w2,w8,w311],[w363,w318,w3,w349,w4,w2,w8],[w82,w3,w349,w4,w8,w367,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_34 : LevelN true stop_T 6 stop_d_6_34 := levelStep_fast (nl := 102) (nx := stop_x_5) (decHints stop_P 15 [17008966061404475615,14429397674911075403,62975]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := (((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ stop_d_6_7))) ++ (((stop_d_6_8 ++ stop_d_6_9) ++ (stop_d_6_10 ++ stop_d_6_11)) ++ ((stop_d_6_12 ++ stop_d_6_13) ++ (stop_d_6_14 ++ (stop_d_6_15 ++ stop_d_6_16))))) ++ ((((stop_d_6_17 ++ stop_d_6_18) ++ (stop_d_6_19 ++ stop_d_6_20)) ++ ((stop_d_6_21 ++ stop_d_6_22) ++ (stop_d_6_23 ++ (stop_d_6_24 ++ stop_d_6_25)))) ++ (((stop_d_6_26 ++ stop_d_6_27) ++ (stop_d_6_28 ++ stop_d_6_29)) ++ ((stop_d_6_30 ++ stop_d_6_31) ++ (stop_d_6_32 ++ (stop_d_6_33 ++ stop_d_6_34))))))
set_option maxRecDepth 16384 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 stop_l_6_7))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_8 stop_l_6_9) (LevelN_append stop_l_6_10 stop_l_6_11)) (LevelN_append (LevelN_append stop_l_6_12 stop_l_6_13) (LevelN_append stop_l_6_14 (LevelN_append stop_l_6_15 stop_l_6_16))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_17 stop_l_6_18) (LevelN_append stop_l_6_19 stop_l_6_20)) (LevelN_append (LevelN_append stop_l_6_21 stop_l_6_22) (LevelN_append stop_l_6_23 (LevelN_append stop_l_6_24 stop_l_6_25)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_26 stop_l_6_27) (LevelN_append stop_l_6_28 stop_l_6_29)) (LevelN_append (LevelN_append stop_l_6_30 stop_l_6_31) (LevelN_append stop_l_6_32 (LevelN_append stop_l_6_33 stop_l_6_34))))))
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 278 = stop_d_6.length := by decide +kernel
def stop_d_7_0 : List (List Nat) := [[w313,w4,w22,w8,w10,w311],[w313,w3,w4,w2,w314,w10,w311],[w3,w4,w2,w314,w10,w311],[w4,w22,w8,w10,w311,w321,w308],[w318,w4,w22,w8,w10,w311,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 215 [3671525078261210011,4565509820806067632,7926529625990148284,14248228405614702235,13578172367463560626,1102556131227644608,1222081700112422097,10193068694038437773,8572443413056281374,16491671169415351773,15398105166609504466,15336362932291556788,15399167998542796212,6579214749378336180,1143312945255538141,15983812537117118705,8031886063458703576,18289732863955156439,12878499787056340342,4562395690332728194,4565248165855556286,5427032942127281599,12691903192945675052,11532077431052153346,14947248544677310299,12880212128638443762,11665085199042718130,34792536614243134]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w322,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w330,w10,w311],[w333,w302,w3,w4,w22,w8,w10,w311],[w333,w3,w4,w22,w8,w10,w311],[w392,w302,w3,w4,w22,w8,w10,w311],[w392,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w10,w311,w335],[w397,w302,w3,w4,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 236 [842445484386137824,3109649966198124743,4570637984964195296,1115499058849440446,914500514791880635,504968797379152655,4545280427421038607,2051987176519137136,17345817033862775031,17969303086824814355,13487362457235561600,10055143199247826079,2064332118706831115,1088776550054217743,2068825418563004408,8857766402257689349,6426393594831807143,809297682169048095,8595976717379089279,11503036613447560922,1006411927546395311,8610142546305381093,5149443239735399444,795716252486156615,13435798413806974135,8502093447071922697,87]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w397,w3,w4,w22,w8,w10,w311],[w3,w4,w399,w22,w8,w10,w311],[w302,w3,w22,w8,w94,w10,w311],[w302,w3,w22,w8,w10,w311,w308],[w302,w3,w4,w329,w8,w10,w311],[w302,w3,w4,w22,w8,w10,w311,w370],[w326,w302,w3,w4,w22,w8,w10,w311],[w4,w22,w8,w10,w311,w308,w347]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 286 [12474738681855025917,17532263694971133471,13310582984553975729,5763857644661856112,505097294225691636,1006396603108885106,5150006299153863686,13308334498160817169,4918428064913453240,12804080160785266491,13956657176955049457,13914292282451882433,17393147244525842657,6100109680765833088,17832617936359014212,17677109373263556487,6147455332668941837,8021222645026977359,17586838039441980145,9186041014140400839,16161431147490797557,4632218162349230321,6554055802119736703,8003433062184973903,8871933553300731892,3742890363392716715,3869864180756762487,17666486596258738767,3166576869561281402,5787176503495278367,11506967800477841365,13045550779100803319,41350256505522]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := [[w318,w3,w22,w8,w10,w311,w308],[w3,w4,w352,w22,w8,w311,w308],[w3,w4,w329,w22,w8,w10,w311,w308],[w3,w4,w329,w22,w8,w10,w308],[w363,w3,w4,w22,w8,w10,w311,w308],[w363,w3,w4,w22,w8,w10,w308],[w3,w4,w340,w22,w8,w10,w311,w308],[w3,w4,w340,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 251 [12656514973249428271,2099210177134309256,2157771594407811948,9602821128264023119,9421618572604803851,1948681448619278411,13261791130615041803,18288361468486571392,17079214777324735308,17685688354165727988,6149935053590884836,5075346055802934671,17784476288744248207,6795653637503156202,17405551991509022071,16089619128006074362,18232417733759912481,17414573474709184991,17645699263023236456,1243048335063774692,17316435740852811076,17451975304237371496,3683369799300112373,17697832833377957137,3593613410880910456,3221704479222931283,8715968926976780175,2158967909076280404,2159530856167645043,1459460448205880211,190169703718389]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := [[w397,w3,w4,w22,w8,w10,w311,w308],[w318,w348,w4,w22,w8,w10,w311],[w392,w318,w3,w4,w22,w8,w10,w311],[w318,w3,w350,w4,w22,w8,w10,w311],[w3,w350,w4,w22,w8,w10,w311],[w318,w3,w349,w4,w22,w8,w311],[w318,w3,w4,w352,w22,w8,w311],[w318,w3,w4,w329,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 225 [5871228479296304539,3397888634705727485,16123764040731239099,17351861251121593649,16338443382232648825,12894572860234840737,931393800518642475,2160636737040000795,17964604443802591012,12228752790370777793,2922596747553541147,10352237304204800715,4299846128205626024,4746577970896257503,10055311041668362425,2159845208026584075,14937225895560183732,885884542787581132,1095533562684214028,4746532277341634812,12804262266939907581,4746542545586279617,17316867349469786303,14799073566803105053,1956002532841288882,15898017069205756828,795971948574364127,15424259907050478363,765823874779336459,11826343756691491565,10349323959234263707,10]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := [[w318,w3,w4,w329,w22,w8,w10],[w363,w318,w3,w4,w22,w8,w10,w311],[w363,w318,w3,w4,w22,w8,w10],[w3,w4,w352,w22,w8,w94,w311],[w3,w4,w352,w22,w8,w311,w370],[w326,w3,w4,w352,w22,w8,w311],[w3,w406,w4,w329,w22,w8,w10,w311],[w3,w4,w329,w22,w393,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 240 [4702115365030658058,16097305386610004250,10349361964150290257,5899516057779539881,12297358606806933321,14203784345481335263,3438773545487814779,12290117411754453233,10304247926590624223,7052625050433032955,12362276875162492400,13673404427487852794,13961207235200794800,13885073403666346429,12808714215826967037,1216466339006296497,16079572495269671196,4980405464145916769,12370223686172531883,17347108248410402012,13384903368105743901,17132162550935177664,3660799977488321520,8511223529684713472,3511059213947523551,17969889421438161171,16409425732282670091,3706708629951217091,13889061798277312735,11969998785304399309,905038149828615674,16129634573764916717,1464616438097]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := [[w3,w4,w22,w393,w8,w10,w311],[w401,w3,w4,w329,w22,w8,w10,w311],[w392,w3,w4,w329,w22,w8,w10,w311],[w3,w4,w329,w22,w8,w94,w10,w311],[w124,w3,w4,w329,w22,w8,w10,w311],[w3,w405,w4,w329,w22,w8,w10,w311],[w391,w3,w4,w329,w22,w8,w10,w311],[w363,w3,w4,w329,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 185 [200676286745921781,16110214063408372879,16102048033719319649,16085544250098122337,10055142941185146721,16125122380343558411,8770502172435263857,550879460801846772,12599510586649015533,2048473240755370287,7849896524356983963,7052433735449435963,17394905025756476415,5899709977552952501,10889128335212080391,14347900454374415857,17631396148935243629,17412064572330543082,566033972371039773,11293857014351861229,8597365042082960415,1225540338647567759,1737809471833841138,977000817630248783,977032687746125568,70085684654308943]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := [[w3,w4,w329,w22,w8,w421,w10,w311],[w3,w4,w22,w8,w421,w10,w311],[w416,w3,w4,w329,w22,w8,w10,w311],[w416,w3,w4,w22,w8,w10,w311],[w358,w3,w4,w329,w8,w10,w311],[w3,w4,w329,w22,w8,w10,w311,w370],[w3,w4,w329,w22,w8,w10,w370],[w326,w3,w4,w329,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 208 [2158264083486043563,1925431638363533688,12352531563440467371,10961186405991345579,2014142209740312235,1204915969504436155,14664247310167391035,9358255429420018995,9358271285180543788,12329716583117370365,3950568072184302347,4301907273492688158,13113268304523419422,16983377382179846971,30680801733244144,13503794926151796432,13223095428471191503,10511130079687414715,17561464271034629041,10352378192730257437,12352717558342700830,8046525895506897773,13523158438932118260,12374593200109772603,12329372201699490574,1435806876389940721,717017076822119345,198150632056193503]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := [[w326,w3,w4,w329,w22,w8,w10],[w425,w363,w3,w4,w22,w8,w10,w311],[w363,w3,w4,w339,w22,w8,w10,w311],[w3,w4,w339,w22,w8,w10,w311],[w397,w363,w3,w4,w22,w8,w10,w311],[w363,w3,w360,w4,w22,w8,w10,w311],[w363,w3,w4,w22,w8,w355,w10,w311],[w363,w3,w4,w22,w355,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 208 [5899532022004514819,10511138829599052727,16359874345468374006,13508298590509009393,3727775984514711439,8727412923128068915,8770005982680486367,13339093175764619743,16090551786158043639,3602195667304185457,11645272884110139645,144733054319140638,15129053475769395722,16797856853033848746,729019716684457034,2159674692311572283,16116765770847587114,4187778995755200113,2254647536442660795,12077342078961065456,9952383026166636020,16293454006173171664,13525364915939701517,3518177423993802707,18199573486625809165,17579552619873917469,6987070096107378717,3518209417565763087,2161483588641612557,50850028270549]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := [[w3,w4,w22,w8,w355,w10,w311],[w3,w4,w22,w355,w10,w311],[w420,w363,w3,w4,w22,w8,w10,w311],[w420,w3,w4,w22,w8,w10,w311],[w363,w3,w4,w22,w361,w10,w311],[w363,w3,w4,w22,w8,w94,w10,w311],[w363,w124,w3,w4,w22,w8,w10,w311],[w363,w3,w405,w4,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 223 [15001525684109455571,11664263790038405936,4513133834444688317,18064791455040352558,16121603517496408891,4254647702286745505,16360783808521517841,801063365737590994,17560061798373241311,5412753972592512880,4346500697827189215,6987069969242644366,1112656511474136591,17540146106293252342,13525365164822806370,12823914036417252138,12732577469816315380,13024317088996571320,13453588730896710330,16412724244932982010,2161043786277189041,12915259532768305002,4376085620338700091,4386782774213611278,224612340032474910,4339251173770809823,17590105473082440462,16112505024527064900,2080938669714309009,14636120149987504607,16130519424269417423,15716987926726004401,17348393509240950843,12817147349270656992,50135507577872884]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := [[w391,w363,w3,w4,w22,w8,w10,w311],[w363,w3,w4,w22,w8,w10,w311,w370],[w363,w3,w4,w22,w8,w10,w370],[w363,w326,w3,w4,w22,w8,w10,w311],[w363,w326,w3,w4,w22,w8,w10],[w318,w3,w2,w8,w10,w311,w321,w308],[w322,w3,w2,w8,w10,w311,w308],[w318,w3,w349,w4,w2,w8,w311,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 150 [2159354933844923412,2159365336252332828,18065547083265209577,1129025480091761181,17708077965991995646,13411143248765758432,16211464675923803067,16122024695008570283,12326717346586211265,4598240311305329651,1872287732013265311,232845480952068339,1180470164080140032,1869525020937247729,2747057112827502067,2159126238935237935,10570469024487540860,2124605361670290521,2159689187759848462,5699320687981439900,3207600]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := [[w318,w3,w438,w2,w8,w10,w311],[w3,w2,w8,w94,w10,w311,w308,w347],[w318,w3,w2,w8,w10,w311,w308,w347],[w3,w4,w2,w8,w10,w311,w347,w323],[w324,w3,w4,w2,w8,w10,w311,w347],[w436,w3,w4,w2,w8,w10,w311,w308],[w3,w4,w2,w8,w439,w10,w311,w308],[w440,w3,w2,w8,w94,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 80 [7740393190156279244,10509901572153456312,2160252137693182396,1005929727282412988,6697406986687225704,10096496992594296591,9044863609900015532,3024661789954914498,8943578612745953196,9019015439372265644,17858376214667272061,32113]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := [[w440,w3,w4,w2,w8,w10,w311,w323],[w318,w3,w348,w2,w8,w10,w311,w308],[w318,w3,w349,w2,w8,w311,w308],[w3,w349,w2,w8,w311,w308],[w3,w348,w4,w2,w8,w367,w10,w311],[w384,w3,w348,w4,w2,w8,w10,w311],[w318,w3,w348,w4,w2,w8,w385,w311],[w318,w3,w348,w349,w4,w2,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 74 [7740553832026259291,15201536670066077944,1131798477724655211,18243918353414599093,2264135222547934162,16081909456709866231,16076525876077313473,2861952486257179697,16090249221679593100,15568368604283981105,57692195654429516]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := [[w3,w348,w349,w4,w2,w8,w311],[w437,w318,w3,w4,w2,w8,w10,w311],[w441,w3,w349,w4,w2,w8,w311],[w3,w349,w4,w2,w442,w8,w311],[w443,w3,w349,w4,w2,w8,w311],[w318,w3,w349,w4,w2,w22,w8,w311],[w318,w82,w3,w349,w4,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 278) (nx := stop_x_6) (decHints stop_P 170 [14181413973182409548,13026293468967715572,814167129082347702,14047043883208814588,813826737308615135,14466260725171877567,1006469439538335228,13889317608693554953,2304835104939738802,5497887352719586993,5459194747295853419,3526512849911469327,1093543285130188863,7722946778826100981,18166133266153992479,15471191539288050684,7769544021480377842,7740300135891017517,10037330559408199743,14048626954408820680,945177247378169707,13817838465197399915,5832936401564648644,1293957154389172104,1093579879268545807,89002742862069]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := (((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ ((stop_d_7_3 ++ stop_d_7_4) ++ (stop_d_7_5 ++ stop_d_7_6))) ++ ((stop_d_7_7 ++ (stop_d_7_8 ++ stop_d_7_9)) ++ ((stop_d_7_10 ++ stop_d_7_11) ++ (stop_d_7_12 ++ stop_d_7_13))))
set_option maxRecDepth 16384 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append (LevelN_append stop_l_7_3 stop_l_7_4) (LevelN_append stop_l_7_5 stop_l_7_6))) (LevelN_append (LevelN_append stop_l_7_7 (LevelN_append stop_l_7_8 stop_l_7_9)) (LevelN_append (LevelN_append stop_l_7_10 stop_l_7_11) (LevelN_append stop_l_7_12 stop_l_7_13))))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 108 = stop_d_7.length := by decide +kernel
def stop_d_8_0 : List (List Nat) := [[w4,w1,w22,w8,w10,w311],[w3,w4,w444,w2,w8,w10,w311],[w313,w3,w4,w2,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 247 [3332680690451759650,9723288354668168395,2242230750570280672,6730020913598755304,458529736082446690,7362924841236832093,10668785691591140957,17586346478553424477,13136508587684925217,430307206225813868,17031852361611616030,2449314316055211101,2446270836288659302,2445559197033520477,2717315167095091295,11074978161201224038,12496563837284852639,3426214347371058705,2518127793425855474,14034541044528459611,7619728163202843342,7375544846999329627,4176440791633421744,17993740239539428198,5447996877475388194,17735064702651702091,5416753153987468129,2519118259065041382,779222036655963]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w4,w22,w8,w10,w311,w321],[w302,w3,w4,w22,w8,w10,w311],[w3,w4,w22,w8,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 225 [2374166467346346464,882472374441742123,15045119856033480494,607706545146168811,14646308804622157935,9291458281409858304,12949910485608101691,16425955551181763761,8032222106339999551,12889319802560316495,16434835765237603841,10237882920205550834,1088635929223893119,1989495191438824696,13283464122585048220,9649964060075841617,16430590159717920850,17574318863095711218,5730175606836905121,6367830343646015314,17392513856468285791,16917961857121660849,8037459426831680434,5442804037337051017,1145616751]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := [[w318,w3,w4,w22,w8,w10,w311],[w3,w4,w352,w22,w8,w311],[w3,w4,w329,w22,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 231 [3294295853860102779,1881084017223802690,12819794562439839679,10055184403685028791,7948770588474706700,14389213783584589514,16478028630768202160,13238629792590635516,13975147995915391729,12738354889231410239,13959205543399109047,137554381221446064,1953237394243194896,2007509920554017099,18107582719401767503,14258954198988880715,630255515646884349,12693605697310208032,10085776782199361564,5647244511559384832,2286429975574999471,4754052725849448957,18167271274908479695,5705202815429046595,5422883413770064884,5626319882071870364,14540910518394034303,8051195827441058297,43982637359912176]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := [[w363,w3,w4,w22,w8,w10,w311],[w3,w4,w2,w8,w10,w311,w321,w308],[w318,w3,w4,w2,w8,w10,w311,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 240 [917801992617892848,3397673790878258930,12626891671868848120,6554056008447018995,11262185400304095163,16145708907250818187,16184796730042129393,8063690399232859127,17867221854160288692,1476960709145917791,2277867839288463246,12647510403260808117,3421708520068502007,12861413556066213567,10149635162803202862,16977684328462734008,14114034784119803097,14396542182224282583,14459921211026287610,3191817919466689991,17201940965829913675,2246660363899316256,13815906446835805887,13983444270740452795,17734941325507912690,12518951212376099341,2246114083574897531,14755707427028259519,13959962008120442054,1115219185420518860,505779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := [[w322,w3,w4,w2,w8,w10,w311],[w3,w4,w438,w2,w8,w10,w311],[w445,w3,w4,w2,w8,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 274 [13180741514666293627,16239853244642320748,13893253851563739057,3109650724036064462,13239934981771211449,16695085554384238093,13239947076181668034,6903221521643613037,13025167422661644977,7384737688245959890,14389535498719480955,13933991106387953584,13742993659631288516,16973713749779069326,16946639372717976448,10663336259949915832,13585315793892916412,1642524341880810428,9015806200756614678,10289810272389740684,7481193374225197899,9048848885801715670,10141975791644440536,14112448258764164287,15612991292433487815,14127581971182291417,9001339650128043703,13585315929020099366,6606053697587473166,3191693465246612927,770975]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := [[w318,w445,w3,w4,w2,w8,w10,w311],[w3,w4,w2,w8,w10,w311,w308,w347],[w440,w3,w4,w2,w8,w10,w311,w308],[w318,w3,w2,w8,w10,w311,w308]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 267 [14021555189172473563,15486589541105233340,7731373702232369882,18144920120475295532,12897127125253655053,8893708542517300443,8870697137176562795,15815459347961203835,16934651452490279868,7480119354517343925,13606140339320487147,6266702644523148530,9042169755673127638,5741100705766693039,8975287989427036043,17488244639488580956,13396938030034418785,5741031229860190158,9916566416608905164,16973706103931519624,14450868885297792636,15469133681359188203,11592132535186028506,7715495037958037391,17777290387822373917,4565540550368586585,15717400097675104135,2119820321754629825,7718591357358563087,6691905332963856157,13087230080817626895,6697122915564673526,10556777287439]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := [[w318,w3,w348,w4,w2,w8,w10,w311],[w441,w318,w3,w4,w2,w8,w10,w311],[w318,w3,w349,w4,w2,w8,w311],[w3,w349,w4,w2,w8,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 108) (nx := stop_x_7) (decHints stop_P 272 [2371064783984884699,5546102323185242415,9286155134160059823,12876551712649179341,12518423446922517709,7826619371070672091,13237996631853157580,17490146810842366145,14824937909010639634,8893708542518950860,14055467032820567147,12974660505871432896,8965500808219966663,5511116678394206934,17637979336585710699,13599863432814574826,14893240385134349132,14357296306000557236,7745334908174587125,8028770205729741007,13970657248434124474,17636576377210778820,5513001822644363258,7731664563245206127,1971480617424858651,13096949034907540316,13957136563780563665,15739849096298198005,5417385244149077682,5475246071998053166,18107843030530391035,18107596736167672651,18107843030530390859,6637175672984566603,14249878844522322971,8064814916344082373,10]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ ((stop_d_8_3 ++ stop_d_8_4) ++ (stop_d_8_5 ++ stop_d_8_6)))
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append (LevelN_append stop_l_8_3 stop_l_8_4) (LevelN_append stop_l_8_5 stop_l_8_6)))
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 23 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w3,w4,w1,w2,w8,w10,w311],[w3,w4,w22,w8,w10,w311],[w3,w4,w2,w8,w10,w311,w321]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 23) (nx := stop_x_8) (decHints stop_P 209 [16299360627882271209,14655251929615210862,17755033070873220630,16139616529034464013,17072125908954969520,7939677278888816635,1081145076834796022,12686359740999954352,12745048358421234175,3671031899268120500,3399974225932235490,10032687038558639138,1418981083295511582,16425000514941984651,5630036859916773553,15196871788587053814,1090152292048398843,7596851076796309426,18427558058976569702,13120897964693393184,11510633012349620588,10141374690567519190,18095744443012049398,18428380096454588155,601348819259270]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w445,w3,w4,w2,w8,w10,w311],[w3,w4,w2,w8,w10,w311,w308],[w318,w3,w4,w2,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 23) (nx := stop_x_8) (decHints stop_P 244 [14657359059912057442,7390959546471421462,18153005996971112646,7071320123702960891,13015202810674355998,18095006248410217423,13339541148682091366,5332179083035841023,16937543229125153257,13099240541823875647,7232550926331671550,6816830524016292587,1511398919498215647,4452721090944118333,6673663585226109905,4579224741416157100,6675454223543215098,6695900448909253789,7304607395792854523,14658250658136416319,14488022191299301983,18425854216323872248,17019383155983966000,17781593573884043100,6907156195446648613,13100323771780234675,10470814777870112509,1111422597551058073,17464796790275819203,3889156643454390160,3527940353853618447]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 6 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w8,w10,w311]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 6) (nx := stop_x_9) (decHints stop_P 44 [13597128122894004985,3399869088263212076,14523155220162096942,13636789993762057368,2125034211820]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 375775690405773310
def wit : Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [8, 15]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 17) (p2 := 19) (p3 := 63) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127434__k13

theorem PEqualNP.Outside.V_meta_127434__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375775690405773310 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375775690405773310 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127434__k13.upper, PEqualNP.Outside.V_meta_127434__k13.lower⟩
