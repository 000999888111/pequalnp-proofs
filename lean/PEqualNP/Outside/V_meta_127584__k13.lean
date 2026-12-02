import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127584__k13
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
def w18 : Nat := 4919131752989213764
def w19 : Nat := 18441953127884061352
def w20 : Nat := 18422801799987261600
def w21 : Nat := 18432294880304474760
def w22 : Nat := 6144140573092896588
def w23 : Nat := 18446727516610621680
def w24 : Nat := 18446743708637331370
def w25 : Nat := 6148925364230250250
def w26 : Nat := 18432388630850633676
def w27 : Nat := 16552803962638
def w28 : Nat := 6148914326164296960
def w29 : Nat := 506099730594793222
def w30 : Nat := 6144129543616877892
def w31 : Nat := 18446462603027742720
def w32 : Nat := 131279970400102
def w33 : Nat := 18446463333172183210
def w34 : Nat := 18446650250148948650
def w35 : Nat := 281105609588650
def w36 : Nat := 18084480250975681272
def w37 : Nat := 18422818335611355050
def w38 : Nat := 18446650104120060552
def w39 : Nat := 6124999948254600960
def w40 : Nat := 6148831905741867530
def w41 : Nat := 12288259087233755784
def w42 : Nat := 1083695196212432650
def w43 : Nat := 18413248040372076424
def w44 : Nat := 281251638476748
def w45 : Nat := 16535624093450
def w46 : Nat := 18446738546086640376
def w47 : Nat := 14443665782165616
def w48 : Nat := 18446479138651836170
def w49 : Nat := 1085102571096313610
def w50 : Nat := 18445894121156311800
def w51 : Nat := 18446742978492890880
def w52 : Nat := 18446743562608443272
def w53 : Nat := 18441958926089912302
def w54 : Nat := 18432383116112624328
def w55 : Nat := 18441942373285949664
def w56 : Nat := 1084821113299406606
def w57 : Nat := 281397667364846
def w58 : Nat := 1022202216686
def w59 : Nat := 18446462749056630818
def w60 : Nat := 361982343462126854
def w61 : Nat := 93896575047014
def w62 : Nat := 11038065953290
def w63 : Nat := 6148909172203540560
def w64 : Nat := 730144440490
def w65 : Nat := 18432372086636605632
def w66 : Nat := 18446744060824649724
def w67 : Nat := 12297834897211043758
def w68 : Nat := 12288259095823690378
def w69 : Nat := 71777149870080240
def w70 : Nat := 12302614525797706426
def w71 : Nat := 723407243118776078
def w72 : Nat := 1081443362038484738
def w73 : Nat := 275951648832250
def w74 : Nat := 18446473641093696010
def w75 : Nat := 12297818344407081120
def w76 : Nat := 18384537154654240546
def w77 : Nat := 14974134298210127822
def w78 : Nat := 8603695420111484774
def w79 : Nat := 1080880446444670730
def w80 : Nat := 187647121205930
def w81 : Nat := 3689330050029789730
def w82 : Nat := 17216958927849057516
def w83 : Nat := 18422818292661682080
def w84 : Nat := 6134559248377599266
def w85 : Nat := 18446743854666219468
def w86 : Nat := 93750546158916
def w87 : Nat := 18389322229259435810
def w88 : Nat := 12297829236444146312
def w89 : Nat := 6148914618222073156
def w90 : Nat := 3689348741727466274
def w91 : Nat := 228483670265806
def w92 : Nat := 1081724837015260930
def w93 : Nat := 12297828652328593920
def w94 : Nat := 18446744009285042160
def w95 : Nat := 18441955618965093612
def w96 : Nat := 1085102588276182798
def w97 : Nat := 18374967589559402410
def w98 : Nat := 14766965545616985324
def w99 : Nat := 1084258163345854222
def w100 : Nat := 42949672970
def w101 : Nat := 6148920210269493850
def w102 : Nat := 1083695153262759680
def w103 : Nat := 18446639212082995360
def w104 : Nat := 18446738554676574970
def w105 : Nat := 275943058897656
def w106 : Nat := 18446743665687658400
def w107 : Nat := 3689347710935314994
def w108 : Nat := 18441677528422547456
def w109 : Nat := 18378907569219370766
def w110 : Nat := 18389322297978912562
def w111 : Nat := 71777192819753210
def w112 : Nat := 18374966902364634890
def w113 : Nat := 6153699838856156518
def w114 : Nat := 12297641881380716578
def w115 : Nat := 16544214028044
def w116 : Nat := 12297923133019193326
def w117 : Nat := 17216960989433360076
def w118 : Nat := 17216961126872313580
def w119 : Nat := 6148915056308737450
def w120 : Nat := 1085097073538173450
def w121 : Nat := 3689294728218739202
def w122 : Nat := 14766965554206919918
def w123 : Nat := 3684563667122271010
def w124 : Nat := 37529424241186
def w125 : Nat := 216739039242486530
def w126 : Nat := 18446744052234715130
def w127 : Nat := 187501092317832
def w128 : Nat := 18446727559560294650
def w129 : Nat := 18398876083363901520
def w130 : Nat := 18374961361856821760
def w131 : Nat := 18398892576038322000
def w132 : Nat := 12249977949226314250
def w133 : Nat := 18085043166569495280
def w134 : Nat := 17361652519204354810
def w135 : Nat := 264913582878960
def w136 : Nat := 18229723555195321596
def w137 : Nat := 868082074056920076
def w138 : Nat := 17940362863843014904
def w139 : Nat := 14178673876263027908
def w140 : Nat := 12258985242972432928
def w141 : Nat := 3674993371882992384
def w142 : Nat := 11718545041224934048
def w143 : Nat := 11683078652985254434
def w144 : Nat := 17294086455919964160
def w145 : Nat := 3458817291183992832
def w146 : Nat := 18388477864458649392
def w147 : Nat := 13511005043687472
def w148 : Nat := 14916149568230969088
def w149 : Nat := 17348130476094714048
def w150 : Nat := 17577817561837401072
def w151 : Nat := 13902824189954408688
def w152 : Nat := 18216212550151634124
def w153 : Nat := 922126094231669964
def w154 : Nat := 67555025218437360
def w155 : Nat := 14770906264011328764
def w156 : Nat := 3689292520605548544
def w157 : Nat := 1012762419733073422
def w158 : Nat := 16204198715729174752
def w159 : Nat := 18374403900871474942
def w160 : Nat := 14902075604643794638
def w161 : Nat := 6076574518398440532
def w162 : Nat := 1084258154755919628
def w163 : Nat := 9570295239278626
def w164 : Nat := 18445899635894321148
def w165 : Nat := 17940354033390252272
def w166 : Nat := 18413247456256524032
def w167 : Nat := 18446612720724707464
def w168 : Nat := 150117696964744
def w169 : Nat := 8608349214746279936
def w170 : Nat := 9838113388281462784
def w171 : Nat := 12297641735351828480
def w172 : Nat := 71776119077928960
def w173 : Nat := 17197820544983690922
def w174 : Nat := 18226345803934399728
def w175 : Nat := 57421771435671756
def w176 : Nat := 14699973487531969536
def w177 : Nat := 14073963587174450
def w178 : Nat := 18017488184300730890
def w179 : Nat := 70369817935872250
def w180 : Nat := 1073741824250
def w181 : Nat := 14355369844473890
def w182 : Nat := 17361641137541017760
def w183 : Nat := 17307597392244174880
def w184 : Nat := 2464069544842502706
def w185 : Nat := 1302123111085380114
def w186 : Nat := 18420003542893920160
def w187 : Nat := 25333134456914010
def w188 : Nat := 6510615555426900570
def w189 : Nat := 18377781652132396810
def w190 : Nat := 18014673391583296000
def w191 : Nat := 144680345676153346
def w192 : Nat := 18389040823002136370
def w193 : Nat := 3616955659187257858
def w194 : Nat := 18446517793357509170
def w195 : Nat := 18446463633819894000
def w196 : Nat := 18070969245931993800
def w197 : Nat := 18446463676769566970
def w198 : Nat := 14355438563950642
def w199 : Nat := 18085042135777344000
def w200 : Nat := 3689067335470166834
def w201 : Nat := 14757448241684217084
def w202 : Nat := 3689348810446943026
def w203 : Nat := 3689292735353913394
def w204 : Nat := 12320347724212513530
def w205 : Nat := 12302333050820930234
def w206 : Nat := 3472891254771167282
def w207 : Nat := 14829735427510750668
def w208 : Nat := 18446743021442563850
def w209 : Nat := 280418414821130
def w210 : Nat := 3689348604288512770
def w211 : Nat := 3689292529195483138
def w212 : Nat := 14355232405520386
def w213 : Nat := 18389322091820482306
def w214 : Nat := 17723341293061797120
def w215 : Nat := 3689292666634436642
def w216 : Nat := 12297266423929547432
def w217 : Nat := 6148633211964773716
def w218 : Nat := 23925716623360080
def w219 : Nat := 18442521884633399280
def w220 : Nat := 3689295827730367234
def w221 : Nat := 14974415764596969420
def w222 : Nat := 17339123182348595370
def w223 : Nat := 71776849222369450
def w224 : Nat := 3472331603352498994
def w225 : Nat := 3689345511912058930
def w226 : Nat := 3472328304817614898
def w227 : Nat := 47851476196393130
def w228 : Nat := 3472330503840870962
def w229 : Nat := 67555068168110330
def w230 : Nat := 18446650593746332410
def w231 : Nat := 18379189027016277770
def w232 : Nat := 18446497924838793248
def w233 : Nat := 68399458738700530
def w234 : Nat := 3689330118749266482
def w235 : Nat := 1085185378065799770
def w236 : Nat := 3473172729747943474
def w237 : Nat := 17294097451036244480
def w238 : Nat := 18388477873048583986
def w239 : Nat := 13511013633622066
def w240 : Nat := 3688504385516614450
def w241 : Nat := 67741985144875770
def w242 : Nat := 13548397028975154
def w243 : Nat := 17362204439681888498
def w244 : Nat := 12306273760625339080
def w245 : Nat := 187990718589690
def w246 : Nat := 6148821211273298000
def w247 : Nat := 1085102579686248204
def w248 : Nat := 18446650241559014056
def w249 : Nat := 281457796907004
def w250 : Nat := 18441958917499977708
def w251 : Nat := 1085102528146640640
def w252 : Nat := 12321755099096394490
def w253 : Nat := 18085043200929233656
def w254 : Nat := 3689329912590836226
def w255 : Nat := 12320347681262840560
def w256 : Nat := 2464351019819278898
def w257 : Nat := 70369774986199280
def w258 : Nat := 18445336677350834170
def w259 : Nat := 55190329766450
def w260 : Nat := 18446462594437808126
def w261 : Nat := 18084778295936289290
def w262 : Nat := 14468034567615334600
def w263 : Nat := 281449206972410
def w264 : Nat := 2814792717434890
def w265 : Nat := 17364456273855836410
def w266 : Nat := 18374967933156786170
def w267 : Nat := 361700842715546880
def w268 : Nat := 18446462645977415690
def w269 : Nat := 71776162027601930
def w270 : Nat := 18432951589394120654
def w271 : Nat := 562958543486978
def w272 : Nat := 18446550907555369040
def w273 : Nat := 17361658016762494970
def w274 : Nat := 264956532551930
def w275 : Nat := 1085086078421893130
def w276 : Nat := 17361641524088074490
def w277 : Nat := 18446744000695107566
def w278 : Nat := 17361553176610775200
def w279 : Nat := 88304527626320
def w280 : Nat := 3472310635322155040
def w281 : Nat := 17578660895846036210
def w282 : Nat := 217019414707634690
def w283 : Nat := 13889330845816246480
def w284 : Nat := 4222167601315850
def w285 : Nat := 18379095568527895050
def w286 : Nat := 14757412919873166556
def w287 : Nat := 17365863648739717370
def w288 : Nat := 18442521927583072250
def w289 : Nat := 18432388776879521774
def w290 : Nat := 146028888098
def w291 : Nat := 66992066674950382
def w292 : Nat := 14355429974016048
def w293 : Nat := 6148914669761680720
def w294 : Nat := 18446649562954181130
def w295 : Nat := 17723342323853948400
def w296 : Nat := 12659530225188581290
def w297 : Nat := 17361464872083148880
def w298 : Nat := 12252792698994076170
def w299 : Nat := 12297917687000660730
def w300 : Nat := 12297652773417781770
def w301 : Nat := 18445055228133048320
def w302 : Nat := 18445336677334449920
def w303 : Nat := 18446744072277895850
def w304 : Nat := 3617229403222899450
def w305 : Nat := 14757395258900269256
def w306 : Nat := 17216886076613765802
def w307 : Nat := 18446744069414584320
def w308 : Nat := 18446744072850505728
def w309 : Nat := 6124988953138320640
def w310 : Nat := 14757170082422194176
def w311 : Nat := 18432388630837526276
def w312 : Nat := 1407396369531050
def w313 : Nat := 14757170083264396026
def w314 : Nat := 4210752250
def w315 : Nat := 18374399485645093626
def w316 : Nat := 14757395257822316680
def w317 : Nat := 18446744073625336570
def w318 : Nat := 3689573991270513402
def w319 : Nat := 6148914691219673168
def w320 : Nat := 71777214294524154
def w321 : Nat := 18432388630850371528
def w322 : Nat := 57421771435409608
def w323 : Nat := 14757395255599039492
def w324 : Nat := 57421771422564356
def w325 : Nat := 225176545447116
def w326 : Nat := 18446462601596108800
def w327 : Nat := 289360691352306692
def w328 : Nat := 18446744073692707578
def w329 : Nat := 225176612818124
def w330 : Nat := 14757395258900270284
def w331 : Nat := 225179913997516
def w332 : Nat := 18085043205308416000
def w333 : Nat := 67372036
def w334 : Nat := 361695345157406720
def w335 : Nat := 18446462602943528960
def w336 : Nat := 84213760
def w337 : Nat := 18446462598817054720
def w338 : Nat := 18084767257954549760
def w339 : Nat := 361700864106168320
def w340 : Nat := 6148914689804861440
def w341 : Nat := 18446744073692839680
def w342 : Nat := 71777214277877760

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

def s1_T : Nat := 3459943208270966788
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,5,[2,3,1],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,5,[2,3,1],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[],[2,13],[0,3,5,6,9,10,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8192]
def s1_QM : List Nat := [1,8,32,64,512,1024,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 127 2 7 128 129 16383 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_5 : LevelN true s1_T 5 s1_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [53216]) s1_cfg (LevelN_nil true s1_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 6 := lowSearch s1_B s1_l_5 (by decide +kernel)

def s2_T : Nat := 8072825513603264520
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (12297829382473034410,5,[2,3,1],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(12297829382473034410,5,[2,3,1],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[],[3,12,13,14],[1,2,4,7,8,11,15])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,4096,8192,16384]
def s2_QM : List Nat := [2,4,16,128,256,2048,32768]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 127 4 7 128 2113665 268435455 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0]]
def s2_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_5 : LevelN true s2_T 5 s2_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [49120]) s2_cfg (LevelN_nil true s2_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 6 := lowSearch s2_B s2_l_5 (by decide +kernel)

def s3_T : Nat := 1446803456761533460
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[],[1]],[2,4],[0,3,5,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,16]
def s3_QM : List Nat := [1,8,32,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 2 4 16 17 255 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w1,w15],[w18,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w3,w4,w15],[w18,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 2 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 2) (nx := s3_x_2) (decHints s3_P 4 [12306]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 1243012464019247424
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,0,8)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[],[6,8,12],[0,2,4,7,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [64,256,4096]
def s4_QM : List Nat := [1,4,16,128,512,1024,8192,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 255 3 8 256 65793 16777215 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0]]
def s4_d_4 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2016]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 6053493218115474434
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[2,3,0],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,5,[2,3,0],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[1,10,12,14],[0,3,5,6,8,9,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,1024,4096,16384]
def s5_QM : List Nat := [1,8,32,64,256,512,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 127 4 7 128 2113665 268435455 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [49120]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 18068717411758045888
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[],[6,7,11,12],[2,3,4,5,8])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [64,128,2048,4096]
def s6_QM : List Nat := [4,8,16,32,256]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 4 5 32 33825 1048575 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 6144123762590896130
def s7_R : List Nat := [0,1,2,3,4]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (217020518514230019,5,[3,4,0],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (4222189076152335,5,[1,4,0],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (56294136361779,5,[2,3,0],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (3689348814741910323,6,[0,2,4,3],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_6 : SliceProp true s7_R s7_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_7 : SliceProp true s7_R s7_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(217020518514230019,5,[3,4,0],false),(4222189076152335,5,[1,4,0],false),(56294136361779,5,[2,3,0],false),(71777214294589695,6,[2,0,1,4],false),(281470681808895,6,[1,0,2,3],false),(3689348814741910323,6,[0,2,4,3],false),(1085102592571150095,6,[0,1,3,4],false),(6148914691236517205,4,[1,2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_7
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,1,2),(3,1,2)]),(0,[(1,0,2),(2,3,1)]),(2,[(2,1,2),(3,1,2)]),(0,[(0,0,2),(1,3,1)]),(0,[(3,1,2),(2,1,2)]),(0,[(1,0,1),(0,0,1)]),(0,[(3,0,1),(3,3,2)]),(1,[(3,0,2),(2,0,2)]),(2,[(1,1,2),(2,3,0)]),(3,[(1,1,3),(1,0,3)]),(0,[(1,0,2),(0,3,1)]),(4,[(1,0,2),(0,4,1)]),(0,[(0,1,2),(1,3,0)]),(3,[(2,1,2),(3,1,2)]),(2,[(0,0,2),(3,3,1)]),(3,[(1,0,3),(3,1,3)]),(2,[(1,1,2)]),(1,[]),(1,[(1,1,2)]),(2,[]),(1,[(1,1,2),(0,3,0)]),(2,[(0,1,2)]),(3,[(1,0,3),(0,4,1)]),(1,[(2,1,2)]),(5,[(1,0,3),(2,4,1)]),(6,[]),(4,[(1,0,3),(3,1,3)]),(1,[(0,1,2),(1,3,0)]),(2,[(0,1,2),(1,3,0)]),(6,[(0,0,3),(1,4,1)]),(2,[(3,1,2)]),(4,[(3,0,1),(2,4,3)]),(1,[(3,1,2)]),(2,[(2,1,2)]),(6,[(1,1,2),(0,0,3)]),(3,[(1,0,3),(0,2,3)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[(2,0,1),(1,3,2)]),(3,[(1,0,2),(1,4,3)]),(1,[(3,0,1),(3,3,2)]),(4,[]),(5,[]),(4,[(2,1,2),(3,1,2)]),(3,[(1,1,2),(2,4,0)]),(3,[(1,1,2),(2,4,3)]),(0,[(1,1,2)]),(3,[(3,0,1),(2,4,2)]),(6,[(1,0,3)]),(2,[(2,0,2),(3,0,2)]),(3,[]),(3,[(0,1,3)]),(4,[(3,1,2)]),(3,[(2,1,2)]),(1,[(0,0,2)]),(3,[(3,1,2)]),(4,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,0,2)]),(5,[(3,0,3)]),(4,[(3,1,3)]),(1,[(0,1,2)]),(4,[(0,1,2),(1,4,3)]),(4,[(1,1,3),(0,4,2)]),(2,[(1,1,2),(0,3,0)]),(4,[(1,1,2),(2,4,3)]),(3,[(0,1,2),(1,4,3)]),(7,[]),(4,[(0,1,2),(1,4,0)]),(0,[(0,1,2)]),(1,[(0,0,2),(1,3,1)]),(2,[(0,0,2),(1,3,1)]),(2,[(1,0,2),(0,3,1)]),(1,[(1,0,2),(2,3,1)]),(3,[(2,2,3),(1,0,3)]),(2,[(2,0,1)]),(4,[(1,0,2),(1,4,3)]),(1,[(2,0,1)]),(1,[(1,0,1)]),(4,[(1,0,3),(2,4,2)]),(6,[(0,0,3)]),(4,[(2,2,3),(3,4,1)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(3,[(1,1,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2)]),(4,[(1,2,3)]),(2,[(1,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1,3]],[1,12,14,18,22,24,26,28],[0,2,3,4,5,6,7,8,9,10,13,15,16,17,19,20,23,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4096,16384,262144,4194304,16777216,67108864,268435456]
def s7_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,8192,32768,65536,131072,524288,1048576,8388608,33554432,134217728,536870912,2147483648]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 92 92 2097151 8 21 2097152 (ofL [4398048608257,35184388866056,134217792]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[20,18,0,42,51,26,43,17,33,68,19,22,55,24,10,9],[49,31,25,59,84,56,23,54,93,34,83,2,16,60,97,5],[95,138,44,106,108,160,163,58,92,98,94,1,104,109,29,118],[131,153,62,85,86,143,101,103,105,148,151,112,114,107,121,125],[126,102,132,134,47,78,142,96,13,21,115,127,129,133,52,224],[3,144,14,147,154,113,119,120,169,166,171,174,130,182,136,135],[46,150,63,191,215,88,4,110,111,27,158,28,167,123,124,128],[173,177,37,50,61,139,159,186,67,187,245,248,249,141,11,145],[146,99,149,155,157,162,116,117,100,178,38,274,45,282,57,172],[64,180,175,196,198,221,222,243,247,254,255,256,257,258,268,269],[15,161,30,164,32,122,170,184,277,283,285,288,53,306,319,327],[168,176,137,323,66,371,190,185,193,194,69,201,206,389,211,200],[214,202,217,218,219,220,230,231,232,74,225,419,420,239,240,246],[250,251,252,253,440,259,263,262,266,156,271,273,181,87,89,165],[39,40,276,292,297,299,309,311,321,140,326,332,307,313,315,339],[328,348,349,350,290,322,360,65,324,179,364,152,183,366,367,372],[377,192,379,381,384,204,387,72,208,209,388]]
def s7_d_1 : List (List Nat) := [[w3,w19]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w3,w20,w21],[w22,w23,w24],[w25,w26,w23],[w27,w28,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [220]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3_0 : List (List Nat) := [[w29,w30,w17,w31],[w32,w30,w2,w17],[w3,w4,w20,w33],[w3,w20,w26,w34],[w35,w3,w2,w21],[w30,w36,w37,w31],[w30,w2,w37,w38],[w39,w40,w4,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 1 [220]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_1 : List (List Nat) := [[w22,w17,w34,w23],[w41,w26,w23,w24],[w25,w4,w17,w23],[w42,w30,w43,w31],[w30,w26,w23,w24],[w44,w30,w37,w23],[w35,w44,w30,w2],[w22,w37,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 5 [944841178331]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_2 : List (List Nat) := [[w45,w3,w26,w24],[w28,w26,w23,w24],[w44,w3,w20,w26],[w3,w17,w21,w46],[w47,w3,w17,w21],[w35,w3,w26,w48],[w49,w28,w26,w31],[w3,w26,w50,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_2 : LevelN true s7_T 3 s7_d_3_2 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 7 [61694754155446482]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_3 : List (List Nat) := [[w3,w26,w46,w51],[w3,w26,w46,w52],[w22,w3,w23,w51],[w28,w26,w53,w23],[w3,w54,w23,w51],[w27,w3,w26,w51],[w44,w3,w17,w55],[w56,w28,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_3 : LevelN true s7_T 3 s7_d_3_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 6 [252625072356143]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_4 : List (List Nat) := [[w57,w28,w2,w26],[w58,w27,w3,w26],[w30,w17,w59,w23],[w30,w2,w59,w51],[w60,w30,w17,w31],[w61,w30,w2,w17],[w62,w63,w26,w51],[w62,w28,w26,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_4 : LevelN true s7_T 3 s7_d_3_4 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 5 [330650356828]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3_5 : List (List Nat) := [[w64,w28,w26,w23],[w3,w65,w51,w66],[w67,w26,w23,w51],[w68,w26,w23,w51],[w44,w69,w3,w65],[w44,w70,w17,w23],[w71,w3,w26,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3_5 : LevelN true s7_T 3 s7_d_3_5 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 2 [481270563039]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
def s7_d_3 : List (List Nat) := ((s7_d_3_0 ++ (s7_d_3_1 ++ s7_d_3_2)) ++ (s7_d_3_3 ++ (s7_d_3_4 ++ s7_d_3_5)))
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append (LevelN_append s7_l_3_0 (LevelN_append s7_l_3_1 s7_l_3_2)) (LevelN_append s7_l_3_3 (LevelN_append s7_l_3_4 s7_l_3_5)))
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 47 = s7_d_3.length := rfl
def s7_d_4_0 : List (List Nat) := [[w72,w3,w1,w17,w31],[w73,w3,w4,w17,w74],[w73,w75,w4,w17,w23],[w73,w63,w4,w17,w23],[w56,w30,w4,w17,w31],[w57,w30,w4,w2,w17],[w57,w56,w3,w4,w17],[w27,w57,w3,w4,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_1 : List (List Nat) := [[w41,w2,w76,w26,w31],[w30,w2,w76,w26,w31],[w72,w3,w76,w26,w31],[w72,w3,w17,w53,w31],[w72,w3,w77,w17,w31],[w30,w78,w2,w17,w31],[w3,w4,w37,w33,w23],[w79,w3,w4,w17,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 9 [5908094566640181026,64731]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_2 : List (List Nat) := [[w80,w3,w2,w17,w21],[w3,w37,w26,w34,w23],[w35,w3,w2,w26,w34],[w3,w4,w17,w20,w34],[w45,w3,w4,w17,w34],[w42,w81,w3,w17,w31],[w56,w3,w37,w26,w31],[w57,w3,w2,w37,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 11 [17711548687253221967,3255610676]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_3 : List (List Nat) := [[w3,w82,w17,w34,w23],[w3,w4,w83,w34,w23],[w30,w41,w2,w37,w31],[w41,w36,w37,w26,w31],[w84,w41,w2,w26,w31],[w41,w2,w37,w26,w38],[w39,w75,w4,w34,w23],[w42,w41,w37,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 13 [4382271060793226783,18358166806886008607,413526]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_4 : List (List Nat) := [[w41,w37,w26,w31,w23],[w41,w2,w26,w31,w24],[w35,w41,w2,w26,w31],[w62,w63,w4,w17,w34],[w42,w30,w37,w26,w31],[w30,w37,w26,w31,w23],[w30,w2,w43,w37,w31],[w30,w2,w26,w31,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 10 [2147456973920786463,1953245]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_5 : List (List Nat) := [[w35,w30,w2,w26,w31],[w30,w2,w37,w31,w85],[w44,w30,w2,w37,w31],[w41,w17,w26,w34,w23],[w30,w17,w26,w34,w23],[w3,w37,w26,w23,w24],[w3,w26,w23,w24],[w44,w3,w37,w26,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 29 [13961682045408959884,2509015023332610425,18289852709274448423,194]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_6 : List (List Nat) := [[w3,w17,w21,w26,w23],[w3,w17,w21,w34,w23],[w3,w17,w21,w23],[w86,w3,w17,w26,w23],[w45,w3,w37,w26,w31],[w3,w17,w87,w34,w23],[w42,w3,w43,w26,w31],[w42,w3,w26,w31,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 25 [17441084626851204866,2310297102093185760,3142612223655656975,31531]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_7 : List (List Nat) := [[w35,w42,w3,w26,w31],[w49,w3,w37,w26,w31],[w35,w3,w2,w26,w24],[w28,w4,w17,w23,w24],[w49,w3,w26,w31,w24],[w45,w3,w4,w17,w24],[w45,w35,w3,w26,w31],[w35,w44,w3,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 22 [17757461818458153458,13895094761483406673,9662772486345]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_8 : List (List Nat) := [[w88,w2,w37,w26,w31],[w89,w2,w37,w26,w31],[w57,w42,w3,w4,w17],[w35,w3,w4,w17,w48],[w45,w3,w4,w37,w51],[w42,w90,w3,w17,w31],[w91,w42,w3,w4,w17],[w45,w3,w4,w17,w48]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 2 [51743]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_9 : List (List Nat) := [[w92,w81,w3,w17,w31],[w92,w3,w17,w87,w31],[w45,w75,w4,w17,w31],[w41,w2,w26,w34,w51],[w30,w2,w26,w34,w51],[w30,w2,w17,w34,w85],[w45,w63,w4,w17,w31],[w93,w4,w37,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 2 [179759]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_10 : List (List Nat) := [[w28,w4,w37,w23,w51],[w3,w4,w20,w37,w51],[w3,w4,w20,w23,w51],[w86,w3,w2,w26,w51],[w3,w4,w20,w31,w94],[w3,w4,w17,w20,w24],[w3,w17,w26,w50,w31],[w3,w17,w20,w95,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 7 [17509730693942671951,63]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_11 : List (List Nat) := [[w3,w4,w20,w83,w31],[w96,w3,w17,w26,w31],[w49,w28,w4,w17,w31],[w49,w90,w3,w17,w31],[w41,w2,w97,w26,w31],[w30,w2,w97,w26,w31],[w79,w3,w97,w26,w31],[w44,w3,w2,w97,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 5 [36348540026671]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_12 : List (List Nat) := [[w3,w98,w17,w31,w23],[w99,w3,w17,w26,w31],[w100,w63,w4,w17,w31],[w80,w44,w30,w2,w17],[w101,w4,w2,w17,w31],[w56,w41,w4,w17,w31],[w57,w41,w4,w2,w17],[w102,w3,w4,w83,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_12 : LevelN true s7_T 4 s7_d_4_12 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 0 []) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_13 : List (List Nat) := [[w3,w4,w17,w38,w46],[w3,w82,w17,w103,w23],[w30,w3,w36,w17,w31],[w3,w82,w83,w31,w23],[w39,w3,w82,w31,w23],[w3,w82,w17,w31,w104],[w3,w17,w26,w31,w46],[w105,w3,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_13 : LevelN true s7_T 4 s7_d_4_13 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 5 [1085557345340207]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_14 : List (List Nat) := [[w3,w82,w17,w23,w51],[w3,w4,w83,w103,w23],[w30,w3,w2,w17,w38],[w3,w17,w26,w38,w23],[w3,w4,w83,w23,w51],[w3,w4,w83,w31,w104],[w3,w17,w26,w38,w46],[w3,w4,w83,w23,w106]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_14 : LevelN true s7_T 4 s7_d_4_14 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 12 [13527632469805199292,3676247145039099]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_15 : List (List Nat) := [[w101,w3,w4,w17,w31],[w101,w4,w17,w31,w23],[w56,w41,w17,w26,w31],[w57,w41,w2,w17,w26],[w22,w3,w17,w31,w23],[w41,w3,w26,w23,w51],[w56,w30,w17,w26,w31],[w57,w30,w2,w17,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_15 : LevelN true s7_T 4 s7_d_4_15 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 9 [17314928035406082575,769506]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_16 : List (List Nat) := [[w3,w26,w53,w23,w51],[w44,w3,w17,w53,w23],[w57,w3,w17,w26,w23],[w3,w17,w54,w31,w23],[w27,w3,w17,w26,w31],[w73,w107,w3,w17,w23],[w56,w3,w17,w26,w108],[w57,w56,w3,w17,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_16 : LevelN true s7_T 4 s7_d_4_16 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 11 [17973702298740980511,861819482631078]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_17 : List (List Nat) := [[w56,w3,w109,w26,w31],[w3,w17,w110,w31,w23],[w56,w3,w26,w31,w51],[w28,w4,w17,w23,w104],[w44,w3,w2,w53,w51],[w57,w3,w2,w26,w51],[w73,w111,w3,w4,w23],[w27,w57,w3,w17,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_17 : LevelN true s7_T 4 s7_d_4_17 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 10 [17436653398566105871,278958911728]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_18 : List (List Nat) := [[w58,w57,w3,w2,w26],[w30,w2,w17,w31,w59],[w3,w17,w26,w59,w23],[w3,w4,w112,w23,w51],[w62,w63,w4,w17,w74],[w62,w101,w4,w17,w31],[w30,w113,w2,w17,w31],[w62,w63,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_18 : LevelN true s7_T 4 s7_d_4_18 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 13 [3419655993138561271,17671863207314322624,18]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_19 : List (List Nat) := [[w62,w63,w4,w17,w51],[w62,w3,w26,w23,w51],[w62,w28,w4,w17,w23],[w30,w3,w26,w23,w51],[w44,w30,w3,w17,w23],[w44,w30,w3,w2,w51],[w30,w114,w2,w17,w31],[w93,w3,w26,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_19 : LevelN true s7_T 4 s7_d_4_19 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 21 [9642540066210627631,2117803306395158031,120982515933]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_20 : List (List Nat) := [[w3,w26,w23,w51,w24],[w64,w3,w26,w23,w51],[w28,w3,w26,w23,w51],[w28,w3,w26,w23],[w3,w65,w26,w23,w51],[w3,w26,w23,w51,w66],[w115,w3,w26,w23,w51],[w3,w116,w17,w26,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_20 : LevelN true s7_T 4 s7_d_4_20 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 33 [17498471625422991405,1004796114949057904,1005954320354189106,2828106574753559106,7735776025268910095]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_21 : List (List Nat) := [[w44,w69,w3,w26,w23],[w44,w3,w17,w65,w23],[w115,w69,w3,w26,w31],[w3,w17,w65,w31,w66],[w67,w17,w26,w31,w23],[w68,w17,w26,w31,w23],[w3,w117,w17,w23,w51],[w49,w3,w26,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_21 : LevelN true s7_T 4 s7_d_4_21 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 13 [2448954802519880434,9264482725879281679,271]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_d_4_22 : List (List Nat) := [[w64,w28,w4,w17,w23],[w3,w116,w2,w26,w51],[w3,w118,w17,w31,w23],[w71,w3,w17,w26,w31],[w119,w4,w2,w17,w31],[w49,w93,w4,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_4_22 : LevelN true s7_T 4 s7_d_4_22 := levelStep_fast (nl := 47) (nx := s7_x_3) (decHints s7_P 4 [463922972431]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := ((((s7_d_4_0 ++ s7_d_4_1) ++ (s7_d_4_2 ++ (s7_d_4_3 ++ s7_d_4_4))) ++ ((s7_d_4_5 ++ (s7_d_4_6 ++ s7_d_4_7)) ++ (s7_d_4_8 ++ (s7_d_4_9 ++ s7_d_4_10)))) ++ (((s7_d_4_11 ++ (s7_d_4_12 ++ s7_d_4_13)) ++ (s7_d_4_14 ++ (s7_d_4_15 ++ s7_d_4_16))) ++ ((s7_d_4_17 ++ (s7_d_4_18 ++ s7_d_4_19)) ++ (s7_d_4_20 ++ (s7_d_4_21 ++ s7_d_4_22)))))
set_option maxRecDepth 16384 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 s7_l_4_1) (LevelN_append s7_l_4_2 (LevelN_append s7_l_4_3 s7_l_4_4))) (LevelN_append (LevelN_append s7_l_4_5 (LevelN_append s7_l_4_6 s7_l_4_7)) (LevelN_append s7_l_4_8 (LevelN_append s7_l_4_9 s7_l_4_10)))) (LevelN_append (LevelN_append (LevelN_append s7_l_4_11 (LevelN_append s7_l_4_12 s7_l_4_13)) (LevelN_append s7_l_4_14 (LevelN_append s7_l_4_15 s7_l_4_16))) (LevelN_append (LevelN_append s7_l_4_17 (LevelN_append s7_l_4_18 s7_l_4_19)) (LevelN_append s7_l_4_20 (LevelN_append s7_l_4_21 s7_l_4_22)))))
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 182 = s7_d_4.length := by decide +kernel
def s7_d_5_0 : List (List Nat) := [[w3,w4,w15,w17,w31,w74],[w11,w3,w4,w17,w31,w104],[w73,w11,w3,w4,w17,w31],[w3,w4,w15,w17,w34,w23],[w120,w3,w4,w15,w17,w31],[w73,w3,w4,w2,w17,w34],[w42,w3,w4,w1,w17,w31],[w41,w1,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 15 [3831917949885460575,8058469]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_1 : List (List Nat) := [[w30,w1,w2,w17,w26,w31],[w73,w3,w4,w15,w17,w23],[w73,w3,w4,w17,w23],[w73,w3,w4,w2,w17,w104],[w56,w3,w4,w1,w17,w31],[w57,w3,w4,w1,w2,w17],[w30,w4,w2,w17,w53,w31],[w120,w3,w4,w17,w31,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 25 [14220258920309446390,18162861124866311631,2814786641]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_2 : List (List Nat) := [[w56,w3,w4,w17,w53,w31],[w56,w3,w4,w17,w31],[w57,w3,w4,w2,w17,w53],[w57,w3,w4,w2,w17],[w62,w73,w3,w4,w17,w31],[w11,w121,w3,w2,w17,w31],[w11,w3,w4,w17,w74,w23],[w3,w4,w17,w74,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 36 [12781017056959774965,5978052472299338807,8009074909233797975,12304148582861056686,85]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_3 : List (List Nat) := [[w3,w4,w17,w31,w74,w104],[w72,w3,w4,w17,w76,w31],[w72,w3,w4,w17,w31],[w11,w81,w3,w2,w17,w31],[w11,w3,w4,w17,w34,w23],[w11,w75,w4,w17,w31,w23],[w11,w63,w3,w4,w17,w31],[w11,w63,w4,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 27 [13607080185578876796,1006481694283772375,12853082207442139907,2095510962]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_4 : List (List Nat) := [[w11,w63,w4,w17,w31],[w3,w4,w122,w2,w37,w31],[w3,w4,w2,w17,w97,w34],[w80,w3,w2,w17,w26,w34],[w80,w81,w3,w2,w17,w34],[w3,w4,w17,w37,w34,w23],[w42,w3,w4,w17,w31,w34],[w3,w4,w2,w37,w34,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 28 [12878112970618560347,17442168617301428162,17526755169059587591,304590537958100946]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_5 : List (List Nat) := [[w35,w3,w4,w2,w17,w34],[w80,w3,w2,w37,w26,w31],[w80,w42,w3,w4,w17,w31],[w41,w4,w2,w37,w26,w31],[w30,w4,w2,w37,w26,w31],[w42,w3,w4,w37,w26,w31],[w3,w4,w17,w34,w23,w104],[w120,w3,w4,w17,w34,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 18 [13236786426046013455,17561823988744656887,2431998874]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_6 : List (List Nat) := [[w41,w3,w2,w37,w26,w31],[w41,w2,w37,w26,w31],[w62,w3,w4,w17,w34,w23],[w30,w3,w2,w37,w26,w31],[w30,w2,w37,w26,w31],[w3,w17,w26,w34,w23],[w42,w3,w37,w26,w31],[w3,w4,w17,w34,w23,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 92 [1967363507676127711,1129081669113985823,1960176615686348275,5530454785352856591,1967303570344309974,3425851701493776267,15568699781841533681,12621320377197589426,12614084942292561932,3436156016198150909,17455689793122803986,17960334981439246147,13813698876166502199,62896]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_7 : List (List Nat) := [[w3,w4,w17,w23,w24],[w35,w3,w2,w37,w26,w31],[w35,w3,w2,w26,w31],[w3,w4,w17,w34,w23,w94],[w44,w3,w2,w37,w26,w31],[w3,w4,w17,w103,w34,w23],[w42,w3,w4,w17,w53,w31],[w56,w3,w4,w17,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 70 [13169572033088713151,13779858302138000307,3453563957348227664,8516025596996912198,17892553363286979855,1420673802879229755,17892700161512109569,2691846299423994677,18644976225163]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_8 : List (List Nat) := [[w57,w3,w4,w2,w17,w37],[w42,w123,w3,w4,w17,w31],[w124,w81,w3,w2,w17,w34],[w3,w4,w17,w37,w31,w48],[w45,w3,w4,w17,w37,w31],[w42,w3,w4,w37,w31,w51],[w42,w3,w4,w17,w31,w24],[w35,w42,w3,w4,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 26 [4560818147836350223,12415137384922592539,7419601355123944779,249249624]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_9 : List (List Nat) := [[w42,w3,w4,w77,w17,w31],[w125,w42,w3,w4,w17,w31],[w42,w3,w4,w17,w31,w48],[w3,w4,w17,w31,w48],[w45,w42,w3,w4,w17,w31],[w45,w3,w4,w17,w31],[w41,w2,w17,w26,w31,w34],[w30,w2,w17,w26,w31,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 38 [12296267307449732939,13531014213179400011,14448867085864804228,17586297009387110592,16127942037901340779,97]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_10 : List (List Nat) := [[w3,w4,w37,w23,w51],[w3,w4,w37,w31,w23,w94],[w3,w4,w17,w37,w23,w24],[w3,w4,w17,w20,w37,w31],[w3,w4,w17,w20,w31,w23],[w3,w4,w17,w20,w31],[w3,w4,w17,w31,w23,w126],[w45,w3,w4,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_10 : LevelN true s7_T 5 s7_d_5_10 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 75 [8594555974863798033,17525021138273629503,8642901859406705949,13801264800925190903,18068254746142594041,3871802585940947643,13532179297275068347,3818137604364942783,13525822315784696655,18114004527867058139,201202568628375]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_11 : List (List Nat) := [[w86,w3,w2,w17,w26,w31],[w93,w4,w2,w17,w34,w51],[w28,w4,w2,w17,w34,w51],[w35,w3,w4,w2,w37,w51],[w49,w3,w4,w17,w31,w34],[w49,w3,w4,w17,w37,w31],[w35,w3,w4,w2,w17,w24],[w28,w4,w2,w17,w31,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_11 : LevelN true s7_T 5 s7_d_5_11 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 26 [17393428933694590820,8439170313776539165,17759433915188596561,15357031736722576413,0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_12 : List (List Nat) := [[w49,w3,w4,w17,w31,w24],[w49,w3,w4,w17,w31],[w45,w35,w3,w4,w17,w31],[w80,w3,w2,w97,w26,w31],[w80,w79,w3,w4,w17,w31],[w3,w4,w17,w33,w23],[w79,w3,w4,w17,w97,w31],[w79,w3,w4,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_12 : LevelN true s7_T 5 s7_d_5_12 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 44 [9952098316808549741,9259199758230353322,12956624076024627727,16406738645679809459,1119922915816971760,558258]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_13 : List (List Nat) := [[w127,w3,w2,w17,w26,w31],[w3,w4,w17,w31,w23,w128],[w100,w3,w4,w17,w31,w23],[w3,w4,w17,w129,w31,w23],[w80,w41,w2,w17,w26,w31],[w80,w30,w2,w17,w26,w31],[w80,w44,w3,w2,w17,w26],[w3,w4,w36,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_13 : LevelN true s7_T 5 s7_d_5_13 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 25 [12101767306294751711,13578077142708291967,16426087455403263984,251951]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_14 : List (List Nat) := [[w3,w4,w2,w17,w26,w38],[w41,w4,w2,w17,w53,w31],[w3,w4,w36,w17,w31],[w3,w4,w2,w17,w38],[w56,w3,w4,w17,w26,w31],[w57,w3,w4,w2,w17,w26],[w62,w63,w4,w2,w17,w31],[w62,w75,w4,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_14 : LevelN true s7_T 5 s7_d_5_14 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 32 [4440126848163241739,15274252332424028601,12896162385755159871,14948518635105222015,33325798598]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_15 : List (List Nat) := [[w41,w3,w36,w17,w26,w31],[w3,w82,w17,w31,w23],[w41,w3,w2,w43,w26,w31],[w30,w41,w3,w2,w17,w31],[w41,w3,w2,w17,w26,w38],[w3,w4,w17,w83,w31,w23],[w3,w4,w83,w31,w23],[w39,w75,w3,w4,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_15 : LevelN true s7_T 5 s7_d_5_15 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 72 [8205432048762715378,2157382516746465790,1008664583113134023,7999501520674148196,12735320770592339703,17641038637044277089,1800665506852691852,14927690919045968112,18180956042995397373,14769697776983789426,13141348628105854223,6265790705613918459,175068913]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_16 : List (List Nat) := [[w41,w3,w2,w17,w53,w31],[w41,w2,w17,w26,w53,w31],[w41,w3,w17,w26,w31,w23],[w41,w3,w2,w26,w31,w51],[w62,w3,w4,w17,w31,w104],[w30,w2,w17,w26,w53,w31],[w3,w17,w26,w53,w31,w23],[w56,w3,w17,w26,w53,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_16 : LevelN true s7_T 5 s7_d_5_16 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 49 [8655349494583357919,10590125845496585995,16725795685428944658,2890731207014937407,1086491412950162929,8036944598029531380,747501840795398653,17910573960133475167,17466785362049309]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_17 : List (List Nat) := [[w56,w3,w17,w26,w31],[w3,w4,w17,w23,w104,w51],[w3,w4,w17,w31,w104,w94],[w44,w3,w2,w17,w53,w31],[w3,w4,w130,w31,w23,w104],[w57,w3,w2,w17,w26,w31],[w57,w3,w2,w17,w26,w53],[w57,w3,w2,w17,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_17 : LevelN true s7_T 5 s7_d_5_17 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 57 [4754554218951794911,8897856077049491727,17305396013717388175,2274844609188186397,1004541286760771864,4752010743121043348,3431195353086817972,2158315898731597573,1005762585112252170,907749306566381518,30476]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_18 : List (List Nat) := [[w73,w3,w4,w17,w23,w104],[w3,w4,w17,w112,w31,w23],[w62,w3,w4,w17,w74,w23],[w62,w63,w3,w4,w17,w31],[w62,w63,w4,w17,w31,w23],[w62,w63,w4,w17,w31],[w62,w3,w17,w26,w31,w23],[w62,w3,w4,w17,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_18 : LevelN true s7_T 5 s7_d_5_18 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 52 [11506149460958561733,11480343419094505968,1006484282409876675,11664075704715079517,4178072760112612344,5497914365066378364,18185430953248485599,11479409306632845555,586740]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_19 : List (List Nat) := [[w3,w4,w17,w131,w31,w23],[w30,w3,w17,w26,w31,w23],[w30,w3,w2,w26,w31,w51],[w30,w3,w2,w17,w31,w85],[w44,w30,w3,w2,w17,w31],[w3,w26,w23,w51],[w44,w3,w17,w26,w23],[w3,w17,w65,w26,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_19 : LevelN true s7_T 5 s7_d_5_19 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 90 [17987903655009853715,17738682706041855794,94529369023687197,17698870351216385803,10338278266317057920,16138682238752136698,11486991196274029201,17325336764390962887,2378463693226798870,9572394848948753,358704347262631714,134897011357966080,13483197219516128757,798679490336]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_20 : List (List Nat) := [[w3,w17,w26,w31,w23,w66],[w115,w3,w17,w26,w31,w23],[w93,w3,w4,w17,w23,w51],[w3,w4,w17,w23,w51,w24],[w64,w3,w4,w17,w23,w51],[w28,w3,w4,w17,w23,w51],[w28,w3,w4,w17,w23],[w44,w3,w2,w26,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_20 : LevelN true s7_T 5 s7_d_5_20 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 71 [15280146466294395247,18094891564775046047,1007855406464163602,17433929698312560389,7718076780082353823,5040399480058525569,3684573406813188093,17420432152059764508,2025764351313747912,4900093390440756335,1375631]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_21 : List (List Nat) := [[w88,w3,w2,w17,w26,w31],[w89,w3,w2,w17,w26,w31],[w44,w3,w2,w17,w26,w85],[w3,w116,w2,w17,w26,w31],[w132,w3,w4,w17,w31,w23],[w3,w4,w133,w17,w31,w51],[w93,w4,w2,w17,w31,w24],[w3,w4,w133,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_21 : LevelN true s7_T 5 s7_d_5_21 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 40 [13735930417325064671,18010557848267059264,1394786551830083252,1207491413952057567,9047924599000404447,4627878873]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_d_5_22 : List (List Nat) := [[w49,w3,w4,w17,w31,w51],[w64,w28,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_5_22 : LevelN true s7_T 5 s7_d_5_22 := levelStep_fast (nl := 182) (nx := s7_x_4) (decHints s7_P 7 [1287941661114960632,14750064112]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := ((((s7_d_5_0 ++ s7_d_5_1) ++ (s7_d_5_2 ++ (s7_d_5_3 ++ s7_d_5_4))) ++ ((s7_d_5_5 ++ (s7_d_5_6 ++ s7_d_5_7)) ++ (s7_d_5_8 ++ (s7_d_5_9 ++ s7_d_5_10)))) ++ (((s7_d_5_11 ++ (s7_d_5_12 ++ s7_d_5_13)) ++ (s7_d_5_14 ++ (s7_d_5_15 ++ s7_d_5_16))) ++ ((s7_d_5_17 ++ (s7_d_5_18 ++ s7_d_5_19)) ++ (s7_d_5_20 ++ (s7_d_5_21 ++ s7_d_5_22)))))
set_option maxRecDepth 16384 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 s7_l_5_1) (LevelN_append s7_l_5_2 (LevelN_append s7_l_5_3 s7_l_5_4))) (LevelN_append (LevelN_append s7_l_5_5 (LevelN_append s7_l_5_6 s7_l_5_7)) (LevelN_append s7_l_5_8 (LevelN_append s7_l_5_9 s7_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s7_l_5_11 (LevelN_append s7_l_5_12 s7_l_5_13)) (LevelN_append s7_l_5_14 (LevelN_append s7_l_5_15 s7_l_5_16))) (LevelN_append (LevelN_append s7_l_5_17 (LevelN_append s7_l_5_18 s7_l_5_19)) (LevelN_append s7_l_5_20 (LevelN_append s7_l_5_21 s7_l_5_22)))))
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 178 = s7_d_5.length := by decide +kernel
def s7_d_6_0 : List (List Nat) := [[w11,w3,w4,w15,w17,w31],[w3,w4,w1,w2,w17,w37,w31],[w80,w3,w4,w2,w15,w17,w31],[w3,w4,w15,w17,w31,w23],[w3,w4,w1,w2,w17,w53,w31],[w3,w4,w2,w17,w53,w31],[w73,w3,w4,w2,w15,w17,w31],[w73,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 149 [2401999428900954709,16086962737841494801,5872577280569991953,2743219515320939973,13689605525542412574,4159631931529891835,17928935643686457825,13807893315336835357,8644374400067033290,13218867317181340117,8948497666674859510,4592787474116590895,69899831674168149,12956794949579867224,2399203011497167]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_1 : List (List Nat) := [[w11,w3,w4,w2,w17,w31,w74],[w3,w4,w2,w17,w76,w31],[w62,w3,w4,w2,w17,w31],[w11,w3,w4,w2,w17,w31,w34],[w11,w3,w4,w17,w31,w23],[w80,w3,w4,w2,w17,w34],[w3,w4,w2,w17,w37,w31,w34],[w80,w3,w4,w2,w17,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 155 [6751194504633097180,14660453092546183647,7070079036436062687,6473303916595080374,8776239474762438045,7839858986461918155,16761158207015519369,13555749057079773617,11173697985980814685,11239818308091494159,8060089807270785947,6133359680086287354,3716894243606691891,17806094103159632694,17608249845667808029,4581344395658486557,2163745273]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_2 : List (List Nat) := [[w3,w4,w2,w17,w34,w23],[w3,w4,w17,w34,w23],[w3,w4,w2,w17,w37,w53,w31],[w120,w3,w4,w2,w17,w31,w34],[w120,w3,w4,w2,w17,w31],[w42,w3,w4,w17,w37,w31],[w42,w3,w4,w17,w31],[w3,w4,w17,w37,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_2 : LevelN true s7_T 6 s7_d_6_2 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 243 [10574332309087935579,13772572852929311199,6252602924218953731,10760702504118515035,3691767456520150533,12659889872063110643,144711141883423741,17114228004291866656,16085728925471506235,12345979628422617665,17406968772807111135,17695744609597120388,6175015236114964368,6566519359220442419,12275617370071190180,1175966283262966363,17370709154234842961,17850333211491889527,14577953078547837332,8884186372632351931,2258538994825736673,12817661920102823101,5439009233688269556,17370686257111321467,1263243717115639569,6877299125297574514,8641686607987208468,12458353221401272115,306084599430847]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_3 : List (List Nat) := [[w3,w4,w2,w17,w34,w51],[w3,w4,w2,w17,w37,w31,w24],[w3,w4,w2,w17,w31,w24],[w35,w3,w4,w2,w17,w37,w31],[w35,w3,w4,w2,w17,w31],[w80,w3,w4,w2,w134,w17,w31],[w3,w4,w122,w2,w17,w31],[w80,w3,w4,w2,w17,w97,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_3 : LevelN true s7_T 6 s7_d_6_3 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 157 [18015013762197830237,5350815119287779467,16081027453601538527,214571525458588993,3115434819108980721,8536140401411259967,11936078249257136847,18157065700818083749,13584913908472333303,9689322267955425743,17620128835233642581,9504674357884024771,7234072649115064711,13319029415313200143,7401495747741307110,5833455004479305395,114264111]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_4 : List (List Nat) := [[w3,w4,w2,w17,w97,w31],[w64,w3,w4,w2,w17,w31],[w80,w3,w2,w17,w26,w31],[w41,w3,w4,w2,w17,w26,w31],[w41,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w26,w53,w31],[w62,w3,w4,w2,w17,w31,w23],[w30,w3,w4,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_4 : LevelN true s7_T 6 s7_d_6_4 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 185 [8826922731506451352,16715207153451231079,10698098027131027679,12211889194568955403,2918896087110957449,17897098797917962996,8827946410145565,545396230160927,13897937228660007048,12319120738570946091,13171780663110399023,1952576216779932737,13345321722328667419,16193030057726053872,1948663418987852208,8704825719241181979,18153148954502296267,5063286423788542811,10102415236076466614,184271]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_5 : List (List Nat) := [[w30,w3,w4,w2,w17,w31],[w41,w3,w2,w17,w26,w31],[w3,w4,w17,w31,w23,w104],[w62,w3,w4,w17,w31,w23],[w30,w3,w2,w17,w26,w31],[w3,w17,w26,w31,w23],[w3,w4,w17,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_5 : LevelN true s7_T 6 s7_d_6_5 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 295 [13309652868868564876,3182988025416541272,10055379211290157535,12370134234578004907,12866691688573906155,1979364960187244332,17600549369435922971,18123012172432845714,1945792662256732189,10311865617283460891,5258919666810594810,1004498093814520603,9358474992159497213,9167391450834935294,1126731764148542961,17483803485201731833,7574480155178103458,1842499708228329695,2160480833726520719,1008724633728442313,3887608416875974606,6907974207769885426,12979357606544989977,17482764792817758463,14100540695260487481,10230192534920232140,5071834128604248242,12710836698414692655,3435027578106861752,11469012324692523257,17577805234150830576,5752779752707238795,16203870031288201488,17293898366941338098,16082088138433825053,2162096161830348705,17319139789795881697,2463365502659436393,1809867681762972128,16571172811380744415,10961508276035423,3319188120179658512,5930014960103903]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6_6 : List (List Nat) := [[w3,w4,w17,w31,w23,w94],[w44,w3,w2,w17,w26,w31],[w93,w3,w4,w2,w17,w31,w51],[w93,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w51,w24],[w64,w3,w4,w2,w17,w31,w51],[w28,w3,w4,w2,w17,w31,w51],[w28,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_6_6 : LevelN true s7_T 6 s7_d_6_6 := levelStep_fast (nl := 178) (nx := s7_x_5) (decHints s7_P 189 [16120910091434923327,16111062859040815521,5827419596322314161,11464369415543381803,2159018323711315481,6945747074707157675,10349536715758043206,1149824521414378748,765341521720745738,2157429958766272256,12643325932116128144,7538567327616981489,10765304104824467641,812151892414160765,811847634132267827,10440223098196242611,4600973342204169739,2260784051778166270,16088821023231095663,18140230207335232177,1653861060701994786,5959024744215248447,2174090640563061556,13020433377433745727,759429399310562]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
def s7_d_6 : List (List Nat) := ((s7_d_6_0 ++ (s7_d_6_1 ++ s7_d_6_2)) ++ ((s7_d_6_3 ++ s7_d_6_4) ++ (s7_d_6_5 ++ s7_d_6_6)))
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append (LevelN_append s7_l_6_0 (LevelN_append s7_l_6_1 s7_l_6_2)) (LevelN_append (LevelN_append s7_l_6_3 s7_l_6_4) (LevelN_append s7_l_6_5 s7_l_6_6)))
def s7_x_6 := toC16 s7_d_6
theorem s7_n_6 : 55 = s7_d_6.length := rfl
def s7_d_7_0 : List (List Nat) := [[w3,w4,w1,w2,w17,w31],[w11,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_0 : LevelN true s7_T 7 s7_d_7_0 := levelStep_fast (nl := 55) (nx := s7_x_6) (decHints s7_P 186 [15820334201267417574,2767496494470190927,2676939191159550694,10517826853153592622,2459033717361017997,6756915540391186912,11430088522036601153,6186913798276363791,2458501101144186389,1537167099043335713,13971325032219916062,4908386074260614730,4378332756783330492,4905618354841984871,1126446454602536212,17603097877283926289,18095267336091354353,14273]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_1 : List (List Nat) := [[w80,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w26,w31],[w3,w4,w17,w31,w23],[w135,w3,w4,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_1 : LevelN true s7_T 7 s7_d_7_1 := levelStep_fast (nl := 55) (nx := s7_x_6) (decHints s7_P 193 [4553409179918140211,10610238780227325846,11513485449317614607,230771217988194184,16365660907868852030,2172541790294337127,1293728270587837508,2163715040580763452,7234546706206303846,2473111843076726886,4630938888507089490,17361693232305549380,14631618165523812783,177874765686700047,3705392677138865712,143644325964300051,2459284384602201635,1507]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7_2 : List (List Nat) := [[w3,w4,w2,w17,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_7_2 : LevelN true s7_T 7 s7_d_7_2 := levelStep_fast (nl := 55) (nx := s7_x_6) (decHints s7_P 69 [3694164590056051168,5597324466648726351,4746887415526913567,27054797405811716,2177141957089034336,4847056153593581905,68]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
def s7_d_7 : List (List Nat) := (s7_d_7_0 ++ (s7_d_7_1 ++ s7_d_7_2))
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := (LevelN_append s7_l_7_0 (LevelN_append s7_l_7_1 s7_l_7_2))
def s7_x_7 := toC16 s7_d_7
theorem s7_n_7 : 8 = s7_d_7.length := rfl
def s7_d_8 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_8 : LevelN true s7_T 8 s7_d_8 := levelStep_fast (nl := 8) (nx := s7_x_7) (decHints s7_P 44 [18178177178647911878,17750416993725396173,4977944363746647488,235963183629844949]) s7_cfg s7_l_7 s7_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 9 := lowSearch s7_B s7_l_8 (by decide +kernel)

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
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 31 3 5 32 1057 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3]]
def s8_d_1 : List (List Nat) := [[w3,w5],[w9,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 2 = s8_d_1.length := rfl
def s8_d_2 : List (List Nat) := [[w0,w3,w2],[w13,w3,w2],[w3,w2,w136],[w137,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 2) (nx := s8_x_1) (decHints s8_P 2 [16]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 4 = s8_d_2.length := rfl
def s8_d_3 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 4) (nx := s8_x_2) (decHints s8_P 4 [12816]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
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
def s9_d_1 : List (List Nat) := [[w4,w138],[w139,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2 : List (List Nat) := [[w0,w4,w2],[w18,w4,w2],[w4,w2,w15],[w11,w4,w2]]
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

def s10_T : Nat := 6710465838364777760
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (12297829382473034410,5,[1,3,2],false) := mkSlice (w := 1) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(12297829382473034410,5,[1,3,2],false)]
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
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2),(0,3,0)]),(1,[(1,0,2)]),(0,[(2,1,2)]),(2,[(0,1,2),(1,3,0)]),(2,[(3,0,1),(3,3,2)]),(2,[]),(0,[(1,1,2)]),(1,[]),(0,[]),(2,[(3,0,2)]),(2,[(1,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(2,[(3,1,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[5,8,11,12,14],[0,1,3,4,6,7,9,13,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,256,2048,4096,16384]
def s10_QM : List Nat := [1,2,8,16,64,128,512,8192,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 14 14 511 5 9 512 68853957121 35184372088831 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[8,7,5,3,4,2,14,16,10,11,12,13,1,9,20,30],[15,18,17,19,0,6,21,22,23,24,25,26,27,28,29,31]]
def s10_d_3 : List (List Nat) := [[w140,w4,w2,w17],[w141,w142,w4,w17],[w143,w144,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [334747]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4_0 : List (List Nat) := [[w145,w3,w4,w2,w17],[w3,w4,w2,w17,w146],[w147,w3,w4,w2,w17],[w3,w4,w148,w2,w17],[w16,w141,w3,w2,w17],[w16,w3,w4,w144,w17],[w141,w3,w2,w17,w26],[w3,w4,w149,w2,w17],[w141,w3,w4,w150,w17],[w141,w3,w151,w4,w17],[w3,w151,w4,w2,w17],[w3,w151,w4,w17],[w3,w4,w2,w152,w17],[w3,w144,w2,w152,w17],[w3,w2,w152,w17],[w153,w3,w144,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_0 : LevelN true s10_T 4 s10_d_4_0 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 27 [2427441388886632003,3971664827891007923,5]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4_1 : List (List Nat) := [[w154,w3,w4,w144,w17],[w3,w4,w155,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4_1 : LevelN true s10_T 4 s10_d_4_1 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 3 [1106]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_d_4 : List (List Nat) := (s10_d_4_0 ++ s10_d_4_1)
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := (LevelN_append s10_l_4_0 s10_l_4_1)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 18 = s10_d_4.length := rfl
def s10_d_5 : List (List Nat) := [[w16,w3,w4,w2,w17],[w3,w4,w2,w17,w26],[w141,w3,w4,w2,w17],[w3,w4,w144,w2,w17],[w154,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 18) (nx := s10_x_4) (decHints s10_P 111 [8896216750076142123,1780806278572061360,12698776566939917952,6934296756059839411,11024829199703675339,11719116784604834569,10022202144668257281,13838191711013232971,12777009058520805492,4372]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
def s10_x_5 := toC16 s10_d_5
theorem s10_n_5 : 5 = s10_d_5.length := rfl
def s10_d_6 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 5) (nx := s10_x_5) (decHints s10_P 14 [12788939103093722594,22]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 4539628700324331584
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,6,14),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,6,[0,1,3,4],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
def s11_Z : List SliceD := [(17361641481138401520,6,[0,1,3,4],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[6,25,27,29],[2,4,7,9,14,17,22,31])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [64,33554432,134217728,536870912]
def s11_QM : List Nat := [4,16,128,512,16384,131072,4194304,2147483648]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 4 8 256 16843009 4294967295 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_6 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_6 : LevelN true s11_T 6 s11_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [147424]) s11_cfg (LevelN_nil true s11_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 7 := lowSearch s11_B s11_l_6 (by decide +kernel)

def s12_T : Nat := 4544413774929526848
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,2,6),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (6148914691236517205,7,[1,3,2,4],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(6148914691236517205,7,[1,3,2,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[6,16,20,27,29],[2,4,7,11,13,14,17,18,19,21,22,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,65536,1048576,134217728,536870912]
def s12_QM : List Nat := [4,16,128,2048,8192,16384,131072,262144,524288,2097152,4194304,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 4095 5 12 4096 281543712968705 1152921504606846975 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_7 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_7 : LevelN true s12_T 7 s12_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [110560]) s12_cfg (LevelN_nil true s12_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 8 := lowSearch s12_B s12_l_7 (by decide +kernel)

def s13_T : Nat := 18163294447063858192
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[4,10,12,13,14],[0,5,6,8,9])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide)) (by decide +kernel)
def s13_PM : List Nat := [16,1024,4096,8192,16384]
def s13_QM : List Nat := [1,32,64,256,512]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 31 5 5 32 1082401 33554431 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := []
def s13_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 18140776105324379072
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[6,7,8,11,12],[2,3,4,5,10])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [64,128,256,2048,4096]
def s14_QM : List Nat := [4,8,16,32,1024]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 31 5 5 32 1082401 33554431 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 18432652736979660800
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,16,17),(1,17,19),(2,8,12),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3689348814741910323,4,[0,2,4,3],false) := mkSlice (w := 0) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
def s15_Z : List SliceD := [(3689348814741910323,4,[0,2,4,3],false),(12297829382473034410,4,[1,2,3,4],false),(6148914691236517205,4,[1,2,3,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[12,13,14,16,19,22,24,25],[0,4,6,7,8,9,10,17,20])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4096,8192,16384,65536,524288,4194304,16777216,33554432]
def s15_QM : List Nat := [1,16,64,128,256,512,1024,131072,1048576]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 3 3 511 8 9 512 9241421688590303745 (ofL [1152921504606846975,4095]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,1,2,3,4]]
def s15_d_4 : List (List Nat) := [[w3,w2,w17,w26,w31],[w156,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
theorem s15_n_4 : 2 = s15_d_4.length := rfl
def s15_d_5 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 2) (nx := s15_x_4) (decHints s15_P 12 [70381933240576]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 15625477333024561368
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[3,4,7],[1,2,5])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [8,16,128]
def s16_QM : List Nat := [2,4,32]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 7 3 3 8 73 511 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_2 : List (List Nat) := [[w3,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 3 := lowSearch s16_B s16_l_2 (by decide +kernel)

def s17_T : Nat := 5855331810808058178
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (1085102592571150095,4,[1,0,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (3689348814741910323,4,[2,0,3],false) := mkSlice (w := 0) s17_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (71777214294589695,5,[1,2,0],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(1085102592571150095,4,[1,0,3],false),(3689348814741910323,4,[2,0,3],false),(71777214294589695,5,[1,2,0],false),(6148914691236517205,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1),(1,0,2)]),(1,[(3,0,1)]),(1,[]),(0,[(1,0,1)]),(0,[]),(2,[]),(2,[(1,0,2),(2,3,1)]),(2,[(1,1,2),(2,3,0)]),(0,[(1,0,2)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(1,[(1,0,2)]),(2,[(3,0,1)]),(3,[]),(0,[(3,0,1)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(2,[(1,0,1)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,6,8,12,14],[0,2,3,4,5,7,9,10,13,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,64,256,4096,16384]
def s17_QM : List Nat := [1,4,8,16,32,128,512,1024,8192,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 18 18 1023 5 10 1024 1100586419201 1125899906842623 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[2,4,5,13,1,21,8,18,19,0,3,20,22,23,25,26],[28,10,15,24,27,9,30,31,17,29,16,32,6,7,11,12],[14,33,34,35,36,37,38]]
def s17_d_2 : List (List Nat) := [[w157,w41,w26],[w157,w30,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [9]) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 2 = s17_d_2.length := rfl
def s17_d_3 : List (List Nat) := [[w41,w1,w2,w26],[w30,w1,w2,w26],[w3,w158,w1,w26],[w3,w2,w159,w26],[w157,w3,w1,w26],[w157,w3,w2,w26],[w157,w3,w26],[w3,w15,w136,w26],[w3,w160,w2,w26],[w161,w3,w2,w26],[w162,w3,w136,w26],[w3,w4,w36,w26],[w56,w3,w4,w26],[w163,w30,w4,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 2) (nx := s17_x_2) (decHints s17_P 12 [79685753260153]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 14 = s17_d_3.length := rfl
def s17_d_4_0 : List (List Nat) := [[w3,w1,w2,w136,w17],[w3,w1,w2,w26],[w3,w4,w158,w1,w17],[w3,w4,w2,w159,w17],[w157,w3,w4,w1,w17],[w157,w3,w4,w2,w17],[w157,w3,w4,w17],[w3,w4,w2,w5,w17],[w3,w4,w15,w136,w17],[w10,w3,w4,w2,w17],[w3,w4,w2,w15,w26],[w3,w4,w160,w2,w17],[w11,w3,w4,w2,w26],[w161,w3,w4,w2,w17],[w3,w2,w136,w26],[w41,w3,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_0 : LevelN true s17_T 4 s17_d_4_0 := levelStep_fast (nl := 14) (nx := s17_x_3) (decHints s17_P 59 [12876271870753177626,4808157413054132776,4263787002812111946,13070494726383487749,33472441650733065]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4_1 : List (List Nat) := [[w3,w4,w2,w26,w53],[w163,w3,w4,w2,w26],[w30,w3,w4,w2,w26],[w3,w4,w2,w26,w164],[w162,w3,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_4_1 : LevelN true s17_T 4 s17_d_4_1 := levelStep_fast (nl := 14) (nx := s17_x_3) (decHints s17_P 14 [4380738053664913067,5972044]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_d_4 : List (List Nat) := (s17_d_4_0 ++ s17_d_4_1)
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := (LevelN_append s17_l_4_0 s17_l_4_1)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 21 = s17_d_4.length := rfl
def s17_d_5 : List (List Nat) := [[w3,w4,w1,w2,w17],[w13,w3,w4,w2,w17],[w3,w4,w2,w15,w17],[w11,w3,w4,w2,w17],[w3,w4,w2,w136,w17],[w3,w4,w2,w26]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 21) (nx := s17_x_4) (decHints s17_P 138 [9705265102575371008,12833203614508976896,12331194090069698230,1373879757267206827,3565544251355908881,282320580533494139,13525454354508657171,72071558370472063,205999146514832129,14395411766930571392,14315925265224567240,11]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 6 = s17_d_5.length := rfl
def s17_d_6 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 6) (nx := s17_x_5) (decHints s17_P 24 [121630318375536752,36426188239361]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 15947489619899112784
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[4,6,8,15],[0,2,5,7,9])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [16,64,256,32768]
def s18_QM : List Nat := [1,4,32,128,512]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 31 4 5 32 33825 1048575 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 8606384421826725128
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (723401728380766730,5,[3,4,1],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (281470681808895,5,[2,0,1,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s19_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (57421771435671756,5,[2,4,0],false) := mkSlice (w := 2) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_5 : SliceProp true s19_R s19_T (47851476196393130,5,[2,4,1],false) := mkSlice (w := 1) s19_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_6 : SliceProp true s19_R s19_T (6148914691236517205,3,[2,4,3],false) := mkSlice (w := 0) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_7 : SliceProp true s19_R s19_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s19_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_8 : SliceProp true s19_R s19_T (14757395258967641292,7,[0,2,4,3],false) := mkSlice (w := 2) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_9 : SliceProp true s19_R s19_T (1085102592571150095,7,[0,4,1,3],false) := mkSlice (w := 0) s19_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_10 : SliceProp true s19_R s19_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s19_B s2_B s2_L (by decide +kernel)
def s19_Z : List SliceD := [(3689348814741910323,4,[0,2,3,4],false),(723401728380766730,5,[3,4,1],false),(281470681808895,5,[2,0,1,3],false),(16557098929935,4,[0,1,3],false),(57421771435671756,5,[2,4,0],false),(47851476196393130,5,[2,4,1],false),(6148914691236517205,3,[2,4,3],false),(12297829382473034410,6,[1,2,3,4],false),(14757395258967641292,7,[0,2,4,3],false),(1085102592571150095,7,[0,4,1,3],false),(71777214294589695,6,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_10
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2)]),(2,[(0,1,2)]),(3,[(0,0,1)]),(4,[(0,1,2),(1,3,0)]),(5,[(0,1,2)]),(6,[]),(7,[]),(8,[]),(8,[(1,0,2),(2,0,2)]),(1,[(1,1,2)]),(9,[(0,0,2),(2,0,1)]),(5,[(2,1,2),(3,1,2)]),(7,[(0,0,3)]),(1,[(2,1,2)]),(8,[(2,0,2)]),(9,[(0,0,2)]),(5,[]),(8,[(0,0,2)]),(4,[(1,1,2)]),(5,[(1,1,2)]),(1,[(3,1,2)]),(5,[(3,1,2)]),(5,[(2,1,2)]),(8,[(3,0,2)]),(2,[]),(9,[]),(9,[(0,0,1)]),(10,[]),(9,[(2,0,1)]),(9,[(1,1,3)]),(8,[(1,2,3)]),(8,[(2,2,3)]),(9,[(2,1,3)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,8,10,20,21,22,25,26,29,30],[0,1,2,4,5,7,9,11,14,17,18,19,23,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,256,1024,1048576,2097152,4194304,33554432,67108864,536870912,1073741824]
def s19_QM : List Nat := [1,2,4,16,32,128,512,2048,16384,131072,262144,524288,8388608,134217728,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 34 34 32767 10 15 32768 (ofL [35185445863425,35185445863425,32769]) (ofL [1152921504606846975,1152921504606846975,1073741823]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[17,7,2,28,8,15,10,11,26,0,3,16,14,25,18,30],[19,1,5,21,29,6,9,38,23,31,13,36,37,20,34,35],[27,12,39,32,33,4,22,24]]
def s19_d_5 : List (List Nat) := [[w0,w3,w165,w17,w31],[w0,w3,w2,w166,w31],[w80,w0,w2,w17,w31,w167],[w80,w0,w2,w17,w167],[w168,w169,w3,w2,w17],[w80,w169,w0,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 67 [12259479524931180217,12259497112839034809,7359463871594243090,12259526928552765815,13484254141608520875,1973106]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
def s19_x_5 := toC16 s19_d_5
theorem s19_n_5 : 6 = s19_d_5.length := rfl
def s19_d_6 : List (List Nat) := [[w170,w0,w3,w2,w17,w31],[w0,w3,w2,w17,w31,w167],[w168,w0,w3,w2,w17,w31],[w169,w0,w3,w2,w17,w31],[w80,w0,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_6 : LevelN true s19_T 6 s19_d_6 := levelStep_fast (nl := 6) (nx := s19_x_5) (decHints s19_P 187 [802270114433290834,4260968344757936139,18096071863056428027,13527524013629995883,13889636006017247529,6967603075234226497,2977653598902732299,13547031685970475922,12361196981657626889,1316784714837363627,3292143566934262289,10533283670888596000,2428040247719869618,2617810938158259068,2440984469004223463,8214573418987985932,1966622]) s19_cfg s19_l_5 s19_n_5 rfl (by decide +kernel)
def s19_x_6 := toC16 s19_d_6
theorem s19_n_6 : 5 = s19_d_6.length := rfl
def s19_d_7_0 : List (List Nat) := [[w0,w3,w2,w17,w31],[w171,w3,w4,w2,w17,w31],[w80,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_0 : LevelN true s19_T 7 s19_d_7_0 := levelStep_fast (nl := 5) (nx := s19_x_6) (decHints s19_P 191 [886149326263333956,2068806998537920796,12762640458551659264,9384159404346290706,16227278906383345098,7184286015445407178,1618490699751904,6147742322112490082,218549830563484756,16225271113040401198,43628751612812882,136161332628666224,3869917767486406990,6623646457001618206,12912747240186887860,13262620985958642866,230575504694850740]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7_1 : List (List Nat) := [[w172,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_7_1 : LevelN true s19_T 7 s19_d_7_1 := levelStep_fast (nl := 5) (nx := s19_x_6) (decHints s19_P 61 [4775419457471254528,12937200338066377771,6602804949092933170,11255378057501751948,230575504819364659]) s19_cfg s19_l_6 s19_n_6 rfl (by decide +kernel)
def s19_d_7 : List (List Nat) := (s19_d_7_0 ++ s19_d_7_1)
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := (LevelN_append s19_l_7_0 s19_l_7_1)
def s19_x_7 := toC16 s19_d_7
theorem s19_n_7 : 5 = s19_d_7.length := rfl
def s19_d_8 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_8 : LevelN true s19_T 8 s19_d_8 := levelStep_fast (nl := 5) (nx := s19_x_7) (decHints s19_P 22 [1496040815076459460,915106175737807116]) s19_cfg s19_l_7 s19_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T : Nat := 3532001901837299972
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s20_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(1085102592571150095,4,[0,1,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,8,13],[0,3,5,6,7,9,10,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,256,8192]
def s20_QM : List Nat := [1,8,32,64,128,512,1024,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 2 2 255 3 8 256 65793 16777215 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def s20_d_3 : List (List Nat) := [[w4,w173,w2,w17],[w3,w4,w174,w17],[w30,w4,w2,w17],[w162,w3,w4,w17],[w175,w141,w3,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 5 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w3,w176,w4,w2,w17],[w3,w4,w2,w17,w26],[w175,w3,w4,w2,w17],[w141,w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 5) (nx := s20_x_3) (decHints s20_P 10 [439449817858]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 4 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w3,w4,w2,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 4) (nx := s20_x_4) (decHints s20_P 13 [16236657661358117856,1]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 6144405237567672322
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (217020518514230019,4,[3,0,4],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (4222189076152335,4,[1,0,4],false) := mkSlice (w := 0) s21_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (56294136361779,5,[2,3,0],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (14355442858917939,4,[2,0,4],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_4 : SliceProp true s21_R s21_T (71777214294589695,6,[2,0,1,4],false) := mkSlice (w := 0) s21_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_5 : SliceProp true s21_R s21_T (3689348814741910323,7,[0,2,3,4],false) := mkSlice (w := 0) s21_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_6 : SliceProp true s21_R s21_T (281470681808895,6,[1,0,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_7 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_8 : SliceProp true s21_R s21_T (1229782938247303441,3,[2,3,4],false) := mkSlice (w := 0) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(217020518514230019,4,[3,0,4],false),(4222189076152335,4,[1,0,4],false),(56294136361779,5,[2,3,0],false),(14355442858917939,4,[2,0,4],false),(71777214294589695,6,[2,0,1,4],false),(3689348814741910323,7,[0,2,3,4],false),(281470681808895,6,[1,0,2,3],false),(6148914691236517205,4,[1,2,3,4],false),(1229782938247303441,3,[2,3,4],false)]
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_8
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[(3,0,1)]),(2,[(2,1,2),(3,1,2)]),(3,[]),(4,[(1,1,3),(2,4,0)]),(1,[]),(4,[]),(5,[]),(5,[(1,1,3)]),(4,[(3,1,3),(2,1,3)]),(2,[(1,1,2),(0,3,0)]),(2,[(1,1,2),(2,3,0)]),(1,[(1,0,2)]),(3,[(1,0,2)]),(4,[(1,1,3),(2,4,2)]),(3,[(3,0,2)]),(2,[(2,0,1),(1,3,2)]),(6,[(1,0,3)]),(0,[]),(6,[(3,0,1),(2,4,2)]),(5,[(1,0,3),(2,4,2)]),(6,[(3,0,1),(2,4,3)]),(5,[(1,0,1),(2,4,2)]),(6,[]),(6,[(1,1,2),(2,4,0)]),(3,[(1,0,1)]),(5,[(1,0,1),(2,1,2)]),(5,[(1,0,1),(1,4,2)]),(7,[]),(6,[(1,1,2),(2,4,3)]),(6,[(1,1,2),(0,4,3)]),(2,[(1,0,2),(2,3,1)]),(6,[(3,1,2),(2,1,2)]),(3,[(3,0,1)]),(5,[(2,0,1),(2,4,2)]),(5,[(2,0,1),(1,4,2)]),(6,[(1,1,3),(1,0,3)]),(6,[(1,0,3),(3,1,3)]),(5,[(0,0,1),(1,4,2)]),(4,[(3,1,3)]),(5,[(1,2,3),(2,4,0)]),(5,[(1,0,2),(1,4,3)]),(5,[(0,0,3),(1,4,2)]),(5,[(1,0,3),(3,2,3)]),(6,[(3,0,1),(3,1,2)]),(5,[(1,0,1),(1,4,3)]),(6,[(3,0,1),(3,1,3)]),(2,[(3,0,2)]),(5,[(2,0,2),(2,4,3)]),(5,[(2,0,3),(1,4,2)]),(6,[(2,2,3),(1,0,3)]),(6,[(1,0,3),(0,2,3)]),(5,[(3,1,3),(1,4,2)]),(5,[(1,1,3),(2,4,2)]),(5,[(1,1,2),(1,4,3)]),(4,[(2,1,3)]),(4,[(1,1,3)]),(2,[(2,0,1)]),(6,[(0,2,3)]),(6,[(1,2,3),(0,2,3)]),(8,[]),(4,[(0,1,3),(1,4,2)]),(4,[(0,1,3),(1,4,0)]),(6,[(3,2,3),(1,4,0)]),(6,[(0,1,2),(1,4,0)]),(6,[(0,1,2),(1,4,3)]),(6,[(0,1,2)]),(6,[(2,1,2)]),(5,[(1,0,1),(2,0,1)]),(6,[(1,1,2)]),(6,[(3,1,2)]),(5,[(1,0,1)]),(5,[(1,1,2),(1,0,1)]),(5,[(1,1,3),(1,0,1)]),(5,[(1,1,3),(2,4,0)]),(5,[(1,0,1),(2,4,3)]),(5,[(2,0,1),(1,4,3)]),(5,[(2,0,1),(2,4,3)]),(5,[(1,0,2),(2,0,2)]),(6,[(3,1,3)]),(5,[(1,0,2)]),(5,[(1,0,2),(1,1,2)]),(5,[(1,0,2),(2,4,1)]),(6,[(1,1,3)]),(5,[(1,2,3),(1,0,2)]),(5,[(1,0,2),(2,4,3)]),(5,[(2,0,2),(1,4,1)]),(5,[(2,0,2),(1,4,3)]),(6,[(2,1,3)]),(2,[]),(5,[(2,0,3),(1,4,1)]),(5,[(2,0,2)]),(6,[(1,0,2),(1,4,3)]),(6,[(1,2,3)]),(5,[(1,1,3),(1,1,2)]),(6,[(2,2,3),(3,4,1)]),(6,[(2,2,3)]),(5,[(1,1,3),(0,4,0)]),(6,[(3,2,3)]),(4,[(0,1,3)]),(6,[(0,1,3)]),(5,[(1,2,3),(2,4,1)]),(5,[(2,0,1)]),(5,[(1,1,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,12,14,16,18,22,24,26,28],[0,2,3,4,5,6,7,8,9,10,11,13,15,17,19,20,21,23,25,27,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4096,16384,65536,262144,4194304,16777216,67108864,268435456]
def s21_QM : List Nat := [1,4,8,16,32,64,128,256,512,1024,2048,8192,32768,131072,524288,1048576,2097152,8388608,33554432,134217728,536870912,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 104 104 4194303 9 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,262143]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[5,6,23,7,28,3,0,17,18,1,22,89,56,69,29,55],[8,21,20,14,41,71,67,24,35,104,36,83,109,66,49,80],[2,112,13,110,111,11,116,25,48,102,105,4,108,119,126,31],[174,216,40,106,107,121,70,74,91,96,113,114,118,131,135,151],[152,159,218,231,45,50,12,115,117,120,123,132,154,165,178,180],[215,228,88,16,122,125,128,130,138,139,142,145,149,153,163,168],[169,170,172,183,189,194,197,204,210,212,223,225,227,233,264,292],[314,315,60,127,129,133,134,140,141,143,144,146,147,150,155,156],[158,161,162,166,173,175,176,177,179,182,184,186,187,188,190,195],[198,199,200,209,217,38,221,224,39,235,239,252,257,260,266,283],[290,298,305,338,73,75,90,124,137,148,27,160,164,167,171,185],[193,196,203,205,206,214,37,220,222,226,238,245,250,255,256,258],[259,265,268,269,271,272,274,47,284,285,301,307,308,311,322,325],[328,76,79,347,103,9,136,26,157,30,181,191,192,201,202,33],[208,211,213,219,229,230,232,234,237,241,242,248,249,253,254,261],[262,263,273,275,276,278,279,280,282,286,287,288,293,296,297,302],[303,304,306,309,53,316,317,321,57,329,334]]
def s21_d_2 : List (List Nat) := [[w177,w28,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_2 : LevelN true s21_T 2 s21_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2 := toC16 s21_d_2
theorem s21_n_2 : 1 = s21_d_2.length := rfl
def s21_d_3_0 : List (List Nat) := [[w177,w3,w178,w31],[w177,w3,w23,w51],[w177,w28,w2,w31],[w10,w28,w17,w23],[w28,w15,w26,w23],[w179,w28,w4,w23],[w180,w177,w3,w23],[w49,w28,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3_0 : LevelN true s21_T 3 s21_d_3_0 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 3 [405227]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_d_3_1 : List (List Nat) := [[w181,w3,w182,w31],[w3,w182,w21,w31],[w181,w3,w183,w31],[w57,w28,w2,w26],[w184,w3,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3_1 : LevelN true s21_T 3 s21_d_3_1 := levelStep_fast (nl := 1) (nx := s21_x_2) (decHints s21_P 0 []) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_d_3 : List (List Nat) := (s21_d_3_0 ++ s21_d_3_1)
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := (LevelN_append s21_l_3_0 s21_l_3_1)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 13 = s21_d_3.length := rfl
def s21_d_4_0 : List (List Nat) := [[w185,w3,w15,w17,w31],[w179,w3,w7,w15,w31],[w10,w3,w15,w186,w31],[w187,w3,w4,w15,w31],[w81,w3,w2,w186,w31],[w81,w3,w2,w17,w103],[w10,w3,w15,w17,w103],[w179,w3,w4,w15,w103]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_0 : LevelN true s21_T 4 s21_d_4_0 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [2457]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_1 : List (List Nat) := [[w10,w188,w3,w17,w31],[w179,w188,w3,w4,w31],[w185,w188,w3,w17,w31],[w187,w188,w3,w4,w31],[w3,w15,w189,w26,w31],[w121,w3,w15,w17,w31],[w11,w10,w3,w190,w31],[w177,w3,w2,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_1 : LevelN true s21_T 4 s21_d_4_1 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [105]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_2 : List (List Nat) := [[w42,w10,w3,w17,w31],[w10,w3,w17,w34,w23],[w179,w81,w3,w2,w31],[w179,w3,w4,w34,w23],[w191,w10,w3,w190,w31],[w179,w3,w2,w192,w31],[w177,w154,w3,w15,w31],[w10,w3,w178,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_2 : LevelN true s21_T 4 s21_d_4_2 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 5 [3958068828]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_3 : List (List Nat) := [[w10,w3,w190,w31,w23],[w179,w10,w3,w31,w23],[w73,w10,w3,w17,w23],[w193,w3,w15,w17,w31],[w135,w179,w10,w3,w31],[w10,w63,w2,w17,w31],[w111,w10,w3,w2,w31],[w177,w3,w2,w192,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_3 : LevelN true s21_T 4 s21_d_4_3 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [105]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_4 : List (List Nat) := [[w72,w10,w3,w17,w31],[w72,w3,w17,w192,w31],[w3,w17,w192,w31,w23],[w177,w3,w17,w31,w23],[w177,w3,w2,w31,w51],[w10,w3,w17,w194,w23],[w10,w75,w2,w17,w31],[w10,w75,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_4 : LevelN true s21_T 4 s21_d_4_4 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [16551420]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_5 : List (List Nat) := [[w10,w63,w17,w31,w23],[w10,w3,w17,w23,w51],[w10,w93,w2,w17,w31],[w10,w28,w2,w17,w31],[w3,w178,w15,w26,w31],[w3,w15,w26,w31,w195],[w154,w3,w196,w15,w31],[w154,w3,w26,w31,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_5 : LevelN true s21_T 4 s21_d_4_5 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 7 [1422680495332860]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_6 : List (List Nat) := [[w73,w154,w3,w26,w31],[w179,w3,w26,w31,w23],[w3,w15,w26,w23,w51],[w69,w3,w15,w26,w31],[w179,w3,w2,w196,w31],[w3,w2,w26,w31,w197],[w180,w3,w2,w26,w31],[w3,w2,w26,w104,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_6 : LevelN true s21_T 4 s21_d_4_6 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 5 [17169437]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_7 : List (List Nat) := [[w111,w3,w2,w26,w31],[w198,w3,w2,w17,w31],[w28,w2,w15,w26,w31],[w3,w2,w199,w26,w31],[w179,w3,w4,w178,w31],[w154,w3,w4,w104,w51],[w154,w3,w4,w199,w31],[w179,w75,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_7 : LevelN true s21_T 4 s21_d_4_7 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 7 [76958716368]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_8 : List (List Nat) := [[w179,w63,w4,w2,w31],[w73,w63,w4,w2,w17],[w179,w75,w4,w31,w23],[w179,w63,w4,w31,w23],[w200,w3,w17,w31,w23],[w73,w179,w3,w4,w23],[w179,w3,w4,w23,w51],[w177,w179,w3,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_8 : LevelN true s21_T 4 s21_d_4_8 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [9182460]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_9 : List (List Nat) := [[w180,w179,w3,w4,w23],[w28,w4,w15,w17,w23],[w179,w3,w201,w15,w31],[w135,w177,w179,w3,w31],[w10,w3,w190,w136,w31],[w107,w3,w2,w190,w31],[w179,w200,w3,w2,w31],[w42,w200,w3,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_9 : LevelN true s21_T 4 s21_d_4_9 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 6 [419864107200]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_10 : List (List Nat) := [[w202,w3,w2,w17,w31],[w179,w107,w3,w2,w31],[w203,w3,w2,w17,w31],[w179,w93,w4,w2,w31],[w179,w28,w4,w2,w31],[w177,w3,w204,w2,w31],[w179,w184,w3,w2,w31],[w177,w179,w205,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_10 : LevelN true s21_T 4 s21_d_4_10 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [7309]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_11 : List (List Nat) := [[w177,w179,w41,w2,w31],[w177,w3,w2,w31,w197],[w180,w177,w3,w2,w31],[w179,w206,w3,w2,w31],[w179,w203,w3,w2,w31],[w107,w63,w2,w17,w31],[w111,w63,w4,w2,w31],[w107,w3,w2,w130,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_11 : LevelN true s21_T 4 s21_d_4_11 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [2246]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_12 : List (List Nat) := [[w111,w107,w3,w2,w31],[w3,w2,w17,w110,w31],[w198,w111,w3,w2,w31],[w3,w207,w2,w17,w31],[w3,w2,w26,w31,w208],[w209,w3,w2,w26,w31],[w210,w3,w2,w17,w31],[w211,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_12 : LevelN true s21_T 4 s21_d_4_12 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [3]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_13 : List (List Nat) := [[w121,w12,w3,w17,w31],[w3,w2,w26,w74,w51],[w212,w3,w2,w17,w31],[w3,w2,w17,w213,w31],[w3,w2,w112,w26,w31],[w3,w2,w214,w26,w31],[w11,w28,w2,w26,w31],[w206,w3,w2,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_13 : LevelN true s21_T 4 s21_d_4_13 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [6]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_14 : List (List Nat) := [[w215,w3,w2,w37,w31],[w35,w3,w2,w26,w34],[w181,w3,w2,w37,w31],[w216,w2,w37,w26,w31],[w217,w2,w37,w26,w31],[w75,w2,w37,w26,w31],[w63,w2,w37,w26,w31],[w3,w2,w26,w23,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_14 : LevelN true s21_T 4 s21_d_4_14 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [1461]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_15 : List (List Nat) := [[w3,w2,w20,w26,w31],[w218,w3,w2,w26,w31],[w49,w3,w37,w26,w31],[w35,w3,w2,w26,w24],[w28,w2,w26,w31,w24],[w3,w182,w26,w31,w24],[w49,w3,w26,w31,w24],[w181,w3,w2,w31,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_15 : LevelN true s21_T 4 s21_d_4_15 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 13 [11533149783126223344,119143379091564]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_16 : List (List Nat) := [[w88,w2,w37,w26,w31],[w89,w2,w37,w26,w31],[w63,w4,w37,w219,w31],[w3,w4,w20,w219,w31],[w220,w3,w2,w17,w31],[w63,w4,w2,w37,w51],[w3,w2,w17,w95,w31],[w3,w221,w2,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_16 : LevelN true s21_T 4 s21_d_4_16 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [2831]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_17 : List (List Nat) := [[w3,w4,w222,w2,w31],[w90,w28,w2,w17,w31],[w49,w28,w4,w17,w31],[w90,w3,w182,w17,w31],[w49,w90,w3,w17,w31],[w223,w3,w4,w182,w31],[w224,w3,w2,w17,w31],[w206,w3,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_17 : LevelN true s21_T 4 s21_d_4_17 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 4 [1819057244]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_18 : List (List Nat) := [[w225,w3,w2,w17,w31],[w154,w215,w3,w2,w31],[w154,w3,w4,w33,w23],[w226,w3,w2,w17,w31],[w227,w154,w63,w4,w31],[w228,w3,w2,w17,w34],[w229,w3,w4,w2,w34],[w3,w2,w97,w26,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_18 : LevelN true s21_T 4 s21_d_4_18 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [92]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_19 : List (List Nat) := [[w3,w2,w26,w195,w34],[w3,w2,w26,w31,w230],[w154,w3,w26,w34,w23],[w181,w154,w3,w2,w31],[w69,w3,w2,w26,w34],[w3,w2,w231,w26,w31],[w120,w3,w2,w26,w51],[w93,w2,w26,w34,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_19 : LevelN true s21_T 4 s21_d_4_19 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [3708]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_20 : List (List Nat) := [[w28,w2,w26,w34,w51],[w3,w2,w21,w34,w51],[w181,w3,w2,w34,w51],[w3,w182,w26,w31,w34],[w3,w2,w21,w31,w24],[w88,w2,w17,w26,w34],[w96,w3,w17,w26,w31],[w181,w3,w2,w87,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_20 : LevelN true s21_T 4 s21_d_4_20 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 5 [66773150973]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_21 : List (List Nat) := [[w223,w3,w2,w87,w31],[w111,w81,w3,w2,w31],[w81,w3,w182,w17,w31],[w49,w81,w3,w17,w31],[w81,w3,w2,w17,w232],[w233,w81,w3,w2,w31],[w81,w3,w183,w17,w31],[w92,w81,w3,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_21 : LevelN true s21_T 4 s21_d_4_21 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [3948]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_22 : List (List Nat) := [[w3,w183,w17,w87,w31],[w92,w3,w17,w87,w31],[w234,w3,w2,w17,w31],[w154,w223,w3,w4,w23],[w235,w3,w4,w17,w31],[w3,w221,w2,w17,w34],[w236,w3,w2,w17,w31],[w228,w3,w237,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_22 : LevelN true s21_T 4 s21_d_4_22 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [4027445263]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_23 : List (List Nat) := [[w229,w228,w3,w2,w31],[w3,w2,w17,w238,w31],[w239,w3,w2,w17,w31],[w228,w3,w2,w17,w194],[w154,w3,w134,w26,w31],[w229,w3,w2,w26,w31],[w240,w3,w2,w17,w31],[w239,w229,w3,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_23 : LevelN true s21_T 4 s21_d_4_23 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [5]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_24 : List (List Nat) := [[w241,w3,w2,w26,w31],[w242,w3,w2,w17,w31],[w154,w56,w3,w26,w31],[w28,w2,w26,w53,w31],[w57,w3,w2,w26,w51],[w154,w3,w243,w26,w31],[w3,w2,w26,w59,w51],[w163,w28,w2,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_24 : LevelN true s21_T 4 s21_d_4_24 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [202359027]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_25 : List (List Nat) := [[w3,w244,w204,w2,w31],[w245,w3,w2,w26,w31],[w3,w204,w26,w31,w23],[w246,w3,w2,w26,w31],[w154,w63,w3,w26,w31],[w154,w247,w3,w26,w31],[w3,w2,w17,w26,w248],[w3,w26,w164,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_25 : LevelN true s21_T 4 s21_d_4_25 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 6 [1472561648]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_26 : List (List Nat) := [[w249,w3,w2,w26,w51],[w3,w2,w83,w26,w31],[w3,w2,w17,w250,w31],[w63,w3,w2,w26,w51],[w28,w3,w2,w26,w23],[w251,w3,w26,w23,w51],[w3,w252,w2,w26,w31],[w3,w133,w26,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_26 : LevelN true s21_T 4 s21_d_4_26 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 2 [1821]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_27 : List (List Nat) := [[w49,w3,w26,w31,w51],[w64,w28,w2,w26,w31],[w3,w253,w17,w26,w31],[w184,w3,w17,w31,w23],[w184,w3,w2,w31,w51],[w3,w204,w4,w23,w51],[w93,w204,w4,w2,w31],[w254,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_27 : LevelN true s21_T 4 s21_d_4_27 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 3 [965788]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_28 : List (List Nat) := [[w154,w63,w3,w4,w51],[w3,w255,w4,w2,w31],[w154,w3,w117,w2,w31],[w154,w3,w4,w133,w31],[w101,w4,w2,w17,w31],[w107,w75,w2,w17,w31],[w111,w75,w4,w2,w31],[w3,w2,w83,w250,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_28 : LevelN true s21_T 4 s21_d_4_28 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 0 []) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_d_4_29 : List (List Nat) := [[w3,w221,w17,w23,w51],[w256,w3,w2,w17,w31],[w119,w4,w2,w17,w31],[w90,w93,w2,w17,w31],[w49,w93,w4,w17,w31],[w257,w3,w4,w133,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4_29 : LevelN true s21_T 4 s21_d_4_29 := levelStep_fast (nl := 13) (nx := s21_x_3) (decHints s21_P 1 [7]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_d_4 : List (List Nat) := ((((s21_d_4_0 ++ (s21_d_4_1 ++ s21_d_4_2)) ++ ((s21_d_4_3 ++ s21_d_4_4) ++ (s21_d_4_5 ++ s21_d_4_6))) ++ (((s21_d_4_7 ++ s21_d_4_8) ++ (s21_d_4_9 ++ s21_d_4_10)) ++ ((s21_d_4_11 ++ s21_d_4_12) ++ (s21_d_4_13 ++ s21_d_4_14)))) ++ (((s21_d_4_15 ++ (s21_d_4_16 ++ s21_d_4_17)) ++ ((s21_d_4_18 ++ s21_d_4_19) ++ (s21_d_4_20 ++ s21_d_4_21))) ++ (((s21_d_4_22 ++ s21_d_4_23) ++ (s21_d_4_24 ++ s21_d_4_25)) ++ ((s21_d_4_26 ++ s21_d_4_27) ++ (s21_d_4_28 ++ s21_d_4_29)))))
set_option maxRecDepth 16384 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_4_0 (LevelN_append s21_l_4_1 s21_l_4_2)) (LevelN_append (LevelN_append s21_l_4_3 s21_l_4_4) (LevelN_append s21_l_4_5 s21_l_4_6))) (LevelN_append (LevelN_append (LevelN_append s21_l_4_7 s21_l_4_8) (LevelN_append s21_l_4_9 s21_l_4_10)) (LevelN_append (LevelN_append s21_l_4_11 s21_l_4_12) (LevelN_append s21_l_4_13 s21_l_4_14)))) (LevelN_append (LevelN_append (LevelN_append s21_l_4_15 (LevelN_append s21_l_4_16 s21_l_4_17)) (LevelN_append (LevelN_append s21_l_4_18 s21_l_4_19) (LevelN_append s21_l_4_20 s21_l_4_21))) (LevelN_append (LevelN_append (LevelN_append s21_l_4_22 s21_l_4_23) (LevelN_append s21_l_4_24 s21_l_4_25)) (LevelN_append (LevelN_append s21_l_4_26 s21_l_4_27) (LevelN_append s21_l_4_28 s21_l_4_29)))))
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_4 : 238 = s21_d_4.length := by decide +kernel
def s21_d_5_0 : List (List Nat) := [[w3,w7,w15,w17,w31],[w3,w7,w2,w17,w31,w34],[w3,w4,w15,w186,w31],[w3,w4,w2,w186,w31,w34],[w3,w4,w15,w17,w31,w103],[w3,w4,w2,w17,w103,w34],[w3,w4,w15,w17,w103],[w188,w3,w4,w15,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_0 : LevelN true s21_T 5 s21_d_5_0 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 36 [3534752844748863488,2045151675601704960,14455969434177161216,64774]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_1 : List (List Nat) := [[w188,w3,w4,w17,w31],[w10,w14,w3,w15,w17,w31],[w179,w14,w3,w4,w15,w31],[w81,w14,w3,w2,w17,w31],[w11,w10,w3,w2,w17,w31],[w179,w11,w3,w4,w2,w31],[w3,w4,w15,w17,w189,w31],[w3,w4,w15,w17,w31,w74]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_1 : LevelN true s21_T 5 s21_d_5_1 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 23 [10190778445302071544,1006477344204511628,941178015370124593]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_2 : List (List Nat) := [[w11,w10,w3,w15,w17,w31],[w11,w3,w15,w17,w26,w31],[w11,w3,w4,w190,w15,w31],[w179,w11,w3,w4,w15,w31],[w10,w3,w2,w17,w37,w31],[w3,w2,w15,w37,w26,w31],[w3,w4,w15,w37,w219,w31],[w42,w3,w4,w15,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_2 : LevelN true s21_T 5 s21_d_5_2 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 19 [17955008453797941498,63317581163925728]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_3 : List (List Nat) := [[w179,w3,w4,w2,w37,w31],[w227,w10,w3,w2,w17,w31],[w227,w154,w3,w4,w15,w31],[w227,w179,w3,w4,w2,w31],[w10,w3,w2,w17,w31,w34],[w81,w3,w2,w15,w17,w31],[w3,w4,w15,w17,w34,w23],[w120,w3,w4,w15,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_3 : LevelN true s21_T 5 s21_d_5_3 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 18 [10044921446220694317,3712153379592479]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_4 : List (List Nat) := [[w179,w3,w4,w2,w31,w34],[w73,w3,w4,w2,w17,w34],[w80,w10,w3,w2,w17,w31],[w80,w179,w3,w4,w2,w31],[w191,w10,w3,w15,w17,w31],[w3,w2,w15,w17,w192,w31],[w177,w3,w2,w15,w17,w31],[w10,w3,w15,w17,w219,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_4 : LevelN true s21_T 5 s21_d_5_4 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 16 [11671578687409459702,41248085306]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_5 : List (List Nat) := [[w154,w10,w3,w15,w17,w31],[w10,w3,w15,w17,w31,w23],[w135,w10,w3,w15,w17,w31],[w10,w3,w2,w190,w15,w31],[w10,w3,w2,w190,w31],[w10,w3,w2,w17,w258,w31],[w179,w10,w3,w2,w15,w31],[w179,w10,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_5 : LevelN true s21_T 5 s21_d_5_5 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 34 [13555716110184339519,8041758729109577980,6456387226251008412,187051100712463]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_6 : List (List Nat) := [[w179,w10,w3,w2,w31],[w10,w3,w2,w17,w31,w104],[w73,w10,w3,w2,w17,w31],[w191,w10,w3,w2,w17,w31],[w10,w3,w2,w17,w192,w31],[w3,w2,w17,w192,w31],[w177,w10,w3,w2,w17,w31],[w177,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_6 : LevelN true s21_T 5 s21_d_5_6 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 35 [4583045235205554026,8042197082287382427,10596913380221112829,18005943716800565196,2499]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_7 : List (List Nat) := [[w10,w3,w2,w17,w31,w194],[w259,w10,w3,w2,w17,w31],[w10,w3,w2,w17,w31,w23],[w10,w3,w17,w31,w23],[w135,w10,w3,w17,w31],[w10,w3,w2,w17,w31,w51],[w154,w3,w15,w26,w31],[w3,w15,w17,w26,w164,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_7 : LevelN true s21_T 5 s21_d_5_7 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 43 [18239466615307287871,4603801123600285665,14121490398837408511,1368653383347793999,17671374130220154880,222054318411584]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_8 : List (List Nat) := [[w3,w15,w17,w26,w31,w23],[w179,w3,w2,w15,w26,w31],[w179,w3,w2,w26,w31],[w3,w2,w196,w15,w17,w31],[w3,w2,w17,w26,w260,w31],[w177,w3,w2,w17,w26,w31],[w3,w2,w17,w26,w31,w104],[w73,w3,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_8 : LevelN true s21_T 5 s21_d_5_8 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 42 [17366811526662582831,5753897881976179268,5717923290698009797,6986225881969527460,364603490597930993]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_9 : List (List Nat) := [[w3,w2,w15,w26,w31,w51],[w179,w3,w4,w15,w219,w31],[w3,w4,w17,w219,w31,w104],[w73,w3,w4,w17,w219,w31],[w3,w4,w15,w17,w31,w94],[w3,w4,w178,w15,w17,w31],[w3,w4,w15,w17,w31,w195],[w154,w179,w3,w4,w15,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_9 : LevelN true s21_T 5 s21_d_5_9 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 20 [17825524673988917071,18334017692329398066,1361906315031]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_10 : List (List Nat) := [[w154,w3,w4,w17,w31,w104],[w73,w154,w3,w4,w17,w31],[w154,w3,w4,w15,w31,w51],[w75,w4,w2,w15,w17,w31],[w63,w4,w2,w15,w17,w31],[w179,w3,w4,w2,w31,w23],[w73,w3,w4,w2,w17,w23],[w75,w4,w15,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_10 : LevelN true s21_T 5 s21_d_5_10 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 22 [2446878538804236045,4826239436808386639,17667392657726895407,405475]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_11 : List (List Nat) := [[w63,w4,w15,w17,w31,w23],[w3,w4,w190,w15,w31,w23],[w3,w4,w17,w258,w31,w23],[w179,w3,w4,w15,w31,w23],[w179,w3,w4,w17,w31,w23],[w179,w3,w4,w31,w23],[w73,w3,w4,w15,w17,w23],[w3,w4,w15,w17,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_11 : LevelN true s21_T 5 s21_d_5_11 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 36 [3452558574364393279,4293324321747444663,5714288774115163679,9179166992462312378,3442150136169367139,6099440]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_12 : List (List Nat) := [[w69,w3,w4,w15,w17,w31],[w3,w201,w15,w17,w31],[w3,w4,w261,w15,w17,w31],[w135,w179,w3,w4,w15,w31],[w135,w179,w3,w4,w31],[w3,w4,w190,w15,w136,w31],[w3,w262,w2,w190,w15,w31],[w3,w4,w2,w190,w159,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_12 : LevelN true s21_T 5 s21_d_5_12 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [224898515241796431,4251398183044710927,115901103854838]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_13 : List (List Nat) := [[w10,w3,w4,w2,w190,w31],[w3,w4,w2,w190,w31,w104],[w73,w3,w4,w2,w190,w31],[w200,w3,w2,w15,w17,w31],[w179,w3,w4,w2,w258,w31],[w200,w3,w2,w17,w258,w31],[w200,w3,w2,w17,w31],[w42,w3,w4,w17,w258,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_13 : LevelN true s21_T 5 s21_d_5_13 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 23 [10638541219276866032,11407480365182762575,35152032506]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_14 : List (List Nat) := [[w3,w4,w2,w17,w31,w126],[w263,w3,w4,w2,w17,w31],[w177,w179,w3,w2,w15,w31],[w264,w179,w3,w4,w15,w31],[w179,w3,w4,w2,w31,w104],[w73,w179,w3,w4,w2,w31],[w177,w179,w3,w2,w17,w31],[w3,w4,w2,w17,w31,w197]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_14 : LevelN true s21_T 5 s21_d_5_14 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 20 [17335432827447866611,2249916369584009193,253502937594]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_15 : List (List Nat) := [[w180,w3,w4,w2,w17,w31],[w179,w3,w4,w2,w31,w51],[w179,w3,w204,w4,w2,w31],[w177,w179,w3,w2,w31],[w179,w3,w4,w2,w265,w31],[w264,w179,w3,w4,w2,w31],[w179,w3,w4,w2,w31,w197],[w180,w179,w3,w4,w2,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_15 : LevelN true s21_T 5 s21_d_5_15 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 32 [6712036210732127472,17415150337410427183,5738986906423027346,6847300357362835309,189768433]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_16 : List (List Nat) := [[w107,w3,w2,w15,w17,w31],[w73,w3,w4,w2,w17,w104],[w111,w3,w4,w2,w15,w31],[w63,w4,w2,w17,w31,w104],[w107,w3,w2,w17,w31,w104],[w107,w3,w2,w17,w31],[w120,w3,w4,w17,w31,w104],[w3,w4,w2,w17,w104,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_16 : LevelN true s21_T 5 s21_d_5_16 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [5553029545386286906,17680852921151863615,17487325579130893138,2447159996065903460,1]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_17 : List (List Nat) := [[w3,w4,w2,w130,w31,w104],[w111,w3,w4,w2,w17,w31],[w111,w3,w4,w2,w31,w104],[w111,w3,w4,w2,w31],[w3,w4,w2,w17,w266,w31],[w93,w4,w2,w15,w17,w31],[w28,w4,w2,w15,w17,w31],[w3,w4,w2,w199,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_17 : LevelN true s21_T 5 s21_d_5_17 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [15023837877761828341,265516072052285204,14192899702027317327,19262730334815]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_18 : List (List Nat) := [[w267,w3,w4,w2,w17,w31],[w11,w3,w2,w189,w26,w31],[w3,w2,w189,w26,w31],[w3,w4,w2,w189,w31,w51],[w3,w4,w2,w17,w31,w208],[w209,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w268],[w11,w121,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_18 : LevelN true s21_T 5 s21_d_5_18 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 28 [12614876957953374079,182391589582228212,1005296653025885231,856060]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_19 : List (List Nat) := [[w12,w3,w4,w17,w31,w74],[w3,w2,w17,w26,w31,w74],[w121,w3,w2,w17,w31,w74],[w121,w3,w2,w17,w31],[w3,w4,w2,w17,w74,w23],[w3,w4,w2,w17,w74,w51],[w269,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w112,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_19 : LevelN true s21_T 5 s21_d_5_19 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 19 [4408832458051508976,17535709617035867823,974910337413]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_20 : List (List Nat) := [[w62,w3,w2,w17,w26,w31],[w11,w3,w2,w37,w26,w31],[w11,w81,w3,w2,w17,w31],[w3,w2,w17,w26,w270,w31],[w271,w3,w2,w17,w26,w31],[w11,w3,w2,w26,w31,w51],[w11,w63,w4,w2,w17,w31],[w3,w4,w2,w214,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_20 : LevelN true s21_T 5 s21_d_5_20 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 13 [9655069030402235951,34604551364395767]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_21 : List (List Nat) := [[w11,w28,w4,w2,w17,w31],[w11,w251,w3,w4,w17,w31],[w3,w4,w2,w17,w272,w34],[w81,w12,w3,w2,w17,w31],[w12,w3,w4,w17,w34,w23],[w120,w12,w3,w4,w17,w31],[w3,w4,w2,w265,w37,w31],[w3,w4,w2,w37,w31,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_21 : LevelN true s21_T 5 s21_d_5_21 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 10 [7858871442663459455]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_22 : List (List Nat) := [[w3,w2,w37,w26,w31,w34],[w81,w3,w2,w17,w37,w31],[w3,w4,w2,w37,w34,w51],[w223,w3,w4,w2,w37,w31],[w35,w3,w4,w2,w17,w34],[w80,w3,w2,w37,w26,w31],[w163,w3,w2,w37,w26,w31],[w3,w2,w37,w26,w258,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_22 : LevelN true s21_T 5 s21_d_5_22 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 21 [17376874665055598943,1466439162606448,725]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_23 : List (List Nat) := [[w42,w3,w2,w37,w26,w31],[w3,w2,w37,w26,w164,w31],[w3,w2,w37,w26,w31,w23],[w3,w2,w37,w26,w31,w24],[w3,w2,w26,w31,w24],[w35,w3,w2,w37,w26,w31],[w35,w3,w2,w26,w31],[w3,w2,w37,w26,w31,w85]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_23 : LevelN true s21_T 5 s21_d_5_23 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 51 [13111849818701475664,15415891644111588735,7059347401714165744,12946424003212328751,1230592380307043129,17724925683869635840,101851088437178]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_24 : List (List Nat) := [[w42,w3,w4,w37,w219,w31],[w3,w4,w37,w219,w31,w23],[w3,w4,w2,w37,w31,w94],[w200,w3,w2,w17,w37,w31],[w3,w4,w2,w17,w31,w48],[w45,w3,w4,w2,w17,w31],[w75,w4,w2,w17,w37,w31],[w63,w4,w2,w17,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_24 : LevelN true s21_T 5 s21_d_5_24 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 16 [16084658376837299375,12670861840366619872,56060]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_25 : List (List Nat) := [[w3,w4,w2,w37,w23,w51],[w3,w4,w2,w17,w23,w24],[w3,w4,w2,w17,w20,w31],[w218,w3,w4,w2,w17,w31],[w93,w4,w2,w37,w31,w51],[w28,w4,w2,w37,w31,w51],[w251,w3,w4,w2,w37,w31],[w35,w3,w4,w2,w37,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_25 : LevelN true s21_T 5 s21_d_5_25 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 16 [17869261899786292655,1008629312074737139,15]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_26 : List (List Nat) := [[w90,w3,w2,w17,w37,w31],[w49,w3,w4,w17,w37,w31],[w35,w3,w4,w2,w17,w24],[w28,w4,w2,w17,w31,w24],[w90,w3,w2,w17,w31,w24],[w90,w3,w2,w17,w31],[w3,w4,w182,w17,w31,w24],[w49,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_26 : LevelN true s21_T 5 s21_d_5_26 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 23 [2247647688208676623,4039634263991118582,13381585234450841263,12411654465464015606,143]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_27 : List (List Nat) := [[w49,w3,w4,w17,w31,w24],[w49,w3,w4,w17,w31],[w223,w3,w4,w2,w31,w24],[w3,w4,w2,w273,w17,w31],[w227,w206,w3,w2,w17,w31],[w227,w154,w3,w4,w265,w31],[w206,w3,w2,w265,w17,w31],[w206,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_27 : LevelN true s21_T 5 s21_d_5_27 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [959000616446720752,17356644881194815404,2281431609995377430,652581234325]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_28 : List (List Nat) := [[w3,w4,w265,w17,w31,w23],[w3,w4,w2,w17,w31,w128],[w274,w3,w4,w2,w17,w31],[w227,w215,w3,w2,w17,w31],[w215,w3,w2,w17,w31,w33],[w215,w3,w2,w17,w31],[w154,w3,w4,w2,w31,w33],[w3,w4,w2,w17,w33,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_28 : LevelN true s21_T 5 s21_d_5_28 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 20 [15253902155677429983,17419795314644851510,107201269531]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_29 : List (List Nat) := [[w275,w3,w4,w2,w17,w31],[w3,w4,w2,w276,w17,w31],[w64,w154,w3,w4,w2,w31],[w227,w81,w3,w2,w17,w31],[w227,w3,w204,w4,w2,w31],[w227,w154,w3,w4,w31,w23],[w3,w4,w2,w17,w129,w31],[w227,w63,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_29 : LevelN true s21_T 5 s21_d_5_29 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 11 [4252440092949295313,1862726031]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_30 : List (List Nat) := [[w227,w69,w3,w4,w2,w31],[w3,w4,w2,w134,w17,w34],[w3,w4,w2,w17,w97,w34],[w80,w3,w2,w17,w26,w34],[w80,w81,w3,w2,w17,w34],[w154,w3,w2,w26,w31,w34],[w3,w2,w17,w26,w34,w23],[w120,w3,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_30 : LevelN true s21_T 5 s21_d_5_30 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 24 [12909835028857536315,5782890816585283830,17328768343666652559,1542508875]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_31 : List (List Nat) := [[w3,w2,w26,w34,w51],[w3,w2,w26,w31,w34,w24],[w3,w2,w17,w26,w34,w85],[w3,w2,w17,w21,w31,w34],[w3,w2,w17,w26,w31,w277],[w181,w3,w2,w17,w26,w31],[w181,w3,w2,w17,w31,w34],[w181,w3,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_31 : LevelN true s21_T 5 s21_d_5_31 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 44 [17679995307329765239,12690575848168158568,17910562140960389007,7734808566027366925,3960242333284310512,13310124384677574671,1802197240]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_32 : List (List Nat) := [[w3,w2,w17,w87,w31,w34],[w124,w81,w3,w2,w17,w34],[w81,w3,w2,w17,w34,w23],[w81,w3,w278,w2,w17,w31],[w81,w3,w2,w17,w31,w104],[w279,w81,w3,w2,w17,w31],[w120,w81,w3,w2,w17,w31],[w81,w3,w2,w17,w34,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_32 : LevelN true s21_T 5 s21_d_5_32 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 15 [2025594517183958923,8039197736911900150,2227]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_33 : List (List Nat) := [[w81,w3,w2,w17,w31,w24],[w223,w81,w3,w2,w17,w31],[w280,w81,w3,w2,w17,w31],[w81,w3,w2,w281,w17,w31],[w282,w81,w3,w2,w17,w31],[w81,w3,w283,w2,w17,w31],[w81,w3,w2,w17,w87,w31],[w3,w2,w17,w87,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_33 : LevelN true s21_T 5 s21_d_5_33 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 19 [13312562425143187471,1287901312745901878,2160812735317645557,160394129]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_34 : List (List Nat) := [[w181,w81,w3,w2,w17,w31],[w81,w3,w2,w17,w219,w31],[w154,w81,w3,w2,w17,w31],[w3,w4,w17,w219,w34,w23],[w3,w4,w2,w17,w34,w94],[w284,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w195,w34],[w3,w4,w2,w17,w31,w230]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_34 : LevelN true s21_T 5 s21_d_5_34 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 12 [448372579782670735,16068325743]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_35 : List (List Nat) := [[w3,w4,w2,w17,w285,w31],[w154,w3,w4,w17,w34,w23],[w154,w3,w4,w2,w34,w51],[w154,w223,w3,w4,w2,w31],[w75,w4,w2,w17,w34,w23],[w63,w4,w2,w17,w34,w23],[w3,w4,w278,w17,w34,w23],[w120,w3,w4,w17,w34,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_35 : LevelN true s21_T 5 s21_d_5_35 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 11 [17559853746550622449,3371462488]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_36 : List (List Nat) := [[w223,w3,w4,w2,w17,w23],[w69,w3,w4,w2,w17,w34],[w3,w4,w278,w17,w31,w104],[w107,w3,w2,w17,w31,w34],[w111,w3,w4,w2,w31,w34],[w3,w286,w2,w17,w31,w34],[w279,w120,w3,w4,w17,w31],[w3,w4,w2,w17,w231,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_36 : LevelN true s21_T 5 s21_d_5_36 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 14 [15234285072995872603,775955974387366900]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_37 : List (List Nat) := [[w120,w3,w4,w2,w17,w51],[w93,w4,w2,w17,w34,w51],[w28,w4,w2,w17,w34,w51],[w251,w3,w4,w2,w17,w34],[w223,w3,w4,w2,w34,w51],[w90,w3,w2,w17,w31,w34],[w3,w4,w182,w17,w31,w34],[w49,w3,w4,w17,w31,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_37 : LevelN true s21_T 5 s21_d_5_37 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 16 [8011498240484531185,10349287315416757939,601207377675]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_38 : List (List Nat) := [[w181,w223,w3,w2,w17,w31],[w3,w4,w2,w287,w17,w31],[w80,w228,w3,w2,w17,w31],[w80,w229,w3,w4,w2,w31],[w228,w3,w2,w134,w17,w31],[w228,w3,w2,w17,w31],[w3,w2,w134,w17,w26,w31],[w3,w4,w134,w17,w219,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_38 : LevelN true s21_T 5 s21_d_5_38 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 24 [3167084691460172019,17375414084295406527,1065994101140348758,23567858078783]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_39 : List (List Nat) := [[w154,w3,w4,w134,w17,w31],[w3,w4,w237,w2,w134,w31],[w3,w4,w2,w17,w288,w31],[w229,w3,w4,w2,w134,w31],[w229,w3,w4,w2,w17,w31],[w229,w3,w4,w2,w31],[w80,w3,w2,w97,w26,w31],[w3,w2,w97,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_39 : LevelN true s21_T 5 s21_d_5_39 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 32 [7070074428997309503,15118398076000457019,1217013959154857172,18100812406055834255,251]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_40 : List (List Nat) := [[w3,w4,w2,w97,w219,w31],[w79,w3,w4,w2,w17,w31],[w3,w2,w17,w26,w289,w31],[w290,w3,w2,w17,w26,w31],[w80,w154,w3,w2,w26,w31],[w241,w3,w4,w2,w17,w31],[w163,w3,w2,w17,w53,w31],[w154,w3,w2,w26,w53,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_40 : LevelN true s21_T 5 s21_d_5_40 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 17 [14929507463558581696,463604337603310515]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_41 : List (List Nat) := [[w3,w2,w17,w53,w164,w31],[w56,w3,w2,w17,w26,w31],[w291,w3,w2,w26,w53,w31],[w3,w2,w26,w53,w31,w51],[w3,w2,w17,w53,w31,w85],[w57,w3,w2,w17,w26,w31],[w3,w2,w243,w17,w26,w31],[w163,w3,w2,w76,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_41 : LevelN true s21_T 5 s21_d_5_41 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 23 [6566775280985299717,2161096142174166519,230487461826]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_42 : List (List Nat) := [[w3,w2,w17,w26,w31,w59],[w163,w154,w3,w2,w26,w31],[w163,w3,w2,w26,w31,w51],[w3,w204,w2,w26,w31],[w3,w2,w26,w31,w195],[w154,w3,w26,w31,w23],[w154,w3,w2,w26,w31,w85],[w216,w3,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_42 : LevelN true s21_T 5 s21_d_5_42 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 73 [17658489938852295887,14754320513400158028,10589489881579225596,17299153538201360117,17370384446053289784,16077296305404476576,17410706127180067632,379162118078168224,17826124667134367951,138]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_43 : List (List Nat) := [[w217,w3,w2,w17,w26,w31],[w3,w17,w26,w164,w31,w23],[w3,w2,w26,w164,w31,w51],[w3,w2,w17,w26,w31,w66],[w249,w3,w2,w17,w26,w31],[w75,w3,w2,w17,w26,w31],[w63,w3,w2,w17,w26,w31],[w3,w2,w26,w23,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_43 : LevelN true s21_T 5 s21_d_5_43 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 56 [11481219175759511393,7033767714139108610,6048777531451186672,17410872111288508165,18388025712041860963,6178076673515364268,269551031]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_44 : List (List Nat) := [[w69,w3,w2,w26,w31,w23],[w69,w3,w2,w26,w31],[w292,w3,w2,w17,w26,w31],[w93,w3,w2,w26,w31,w51],[w3,w2,w26,w31,w51,w24],[w64,w3,w2,w26,w31,w51],[w28,w3,w2,w26,w31,w51],[w28,w3,w2,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_44 : LevelN true s21_T 5 s21_d_5_44 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 57 [229982922551980288,8980452599961498864,8167013156129222879,13043583339044716413,17527754443979863222,1248905551345930081,9177486263579047759,790186932219]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_45 : List (List Nat) := [[w3,w2,w26,w31,w51,w94],[w251,w3,w2,w26,w31,w51],[w88,w3,w2,w17,w26,w31],[w89,w3,w2,w17,w26,w31],[w247,w3,w2,w17,w26,w31],[w63,w3,w4,w17,w219,w31],[w69,w3,w4,w219,w31,w23],[w293,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_45 : LevelN true s21_T 5 s21_d_5_45 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [17310143509269147648,6636212084074979853,12617062441441686079,28]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_46 : List (List Nat) := [[w251,w3,w4,w17,w31,w94],[w69,w3,w4,w2,w31,w94],[w184,w3,w204,w2,w17,w31],[w184,w3,w2,w17,w31],[w245,w3,w4,w2,w17,w31],[w3,w204,w4,w17,w31,w23],[w3,w204,w4,w2,w31,w51],[w3,w4,w2,w17,w31,w294]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_46 : LevelN true s21_T 5 s21_d_5_46 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 27 [2160204530985399091,9365076035728439604,9364284884223476191,17511296366032601567,29725]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_47 : List (List Nat) := [[w246,w3,w4,w2,w17,w31],[w154,w63,w3,w4,w17,w31],[w154,w3,w4,w23,w51],[w154,w3,w4,w31,w23,w94],[w154,w93,w3,w4,w2,w31],[w154,w251,w3,w4,w31,w51],[w3,w82,w2,w17,w31,w23],[w3,w4,w2,w83,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_47 : LevelN true s21_T 5 s21_d_5_47 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 25 [333083791738728607,17446701565165440463,16135535633255829849,79729847196055105]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_48 : List (List Nat) := [[w75,w4,w2,w17,w31,w104],[w3,w82,w2,w17,w31],[w3,w4,w2,w17,w83,w31],[w3,w4,w2,w83,w31],[w107,w3,w2,w17,w31,w23],[w111,w3,w4,w2,w31,w23],[w62,w63,w4,w2,w17,w31],[w3,w4,w2,w17,w131,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_48 : LevelN true s21_T 5 s21_d_5_48 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 20 [2184192854241067487,4572272039308817727,2159264864054404149,14131720998373502932]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_49 : List (List Nat) := [[w63,w3,w4,w2,w17,w51],[w28,w3,w4,w2,w17,w23],[w251,w3,w4,w17,w23,w51],[w69,w3,w4,w2,w23,w51],[w3,w252,w4,w2,w17,w31],[w3,w117,w2,w17,w31,w51],[w3,w4,w133,w17,w31,w51],[w93,w4,w2,w17,w31,w24]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_49 : LevelN true s21_T 5 s21_d_5_49 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 18 [18072880388881251759,12777239018248209693,17901794353859468787,18553451805]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_50 : List (List Nat) := [[w3,w117,w2,w17,w31],[w3,w4,w2,w133,w17,w31],[w3,w4,w133,w17,w31],[w90,w3,w2,w17,w31,w51],[w49,w3,w4,w17,w31,w51],[w64,w28,w4,w2,w17,w31],[w3,w4,w2,w295,w17,w31],[w3,w221,w2,w17,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_50 : LevelN true s21_T 5 s21_d_5_50 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 25 [11825886582892425700,16077359961612366047,6133337753409289776,17605098618565549931,16103974546033467386,81]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_d_5_51 : List (List Nat) := [[w3,w296,w4,w2,w17,w31],[w251,w3,w221,w2,w17,w31],[w3,w221,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5_51 : LevelN true s21_T 5 s21_d_5_51 := levelStep_fast (nl := 238) (nx := s21_x_4) (decHints s21_P 16 [1150101325783888812,18090779929521154299,18388443229773099021,176]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_d_5 : List (List Nat) := (((((s21_d_5_0 ++ (s21_d_5_1 ++ s21_d_5_2)) ++ (s21_d_5_3 ++ (s21_d_5_4 ++ s21_d_5_5))) ++ ((s21_d_5_6 ++ (s21_d_5_7 ++ s21_d_5_8)) ++ ((s21_d_5_9 ++ s21_d_5_10) ++ (s21_d_5_11 ++ s21_d_5_12)))) ++ (((s21_d_5_13 ++ (s21_d_5_14 ++ s21_d_5_15)) ++ (s21_d_5_16 ++ (s21_d_5_17 ++ s21_d_5_18))) ++ ((s21_d_5_19 ++ (s21_d_5_20 ++ s21_d_5_21)) ++ ((s21_d_5_22 ++ s21_d_5_23) ++ (s21_d_5_24 ++ s21_d_5_25))))) ++ ((((s21_d_5_26 ++ (s21_d_5_27 ++ s21_d_5_28)) ++ (s21_d_5_29 ++ (s21_d_5_30 ++ s21_d_5_31))) ++ ((s21_d_5_32 ++ (s21_d_5_33 ++ s21_d_5_34)) ++ ((s21_d_5_35 ++ s21_d_5_36) ++ (s21_d_5_37 ++ s21_d_5_38)))) ++ (((s21_d_5_39 ++ (s21_d_5_40 ++ s21_d_5_41)) ++ (s21_d_5_42 ++ (s21_d_5_43 ++ s21_d_5_44))) ++ ((s21_d_5_45 ++ (s21_d_5_46 ++ s21_d_5_47)) ++ ((s21_d_5_48 ++ s21_d_5_49) ++ (s21_d_5_50 ++ s21_d_5_51))))))
set_option maxRecDepth 16384 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_0 (LevelN_append s21_l_5_1 s21_l_5_2)) (LevelN_append s21_l_5_3 (LevelN_append s21_l_5_4 s21_l_5_5))) (LevelN_append (LevelN_append s21_l_5_6 (LevelN_append s21_l_5_7 s21_l_5_8)) (LevelN_append (LevelN_append s21_l_5_9 s21_l_5_10) (LevelN_append s21_l_5_11 s21_l_5_12)))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_13 (LevelN_append s21_l_5_14 s21_l_5_15)) (LevelN_append s21_l_5_16 (LevelN_append s21_l_5_17 s21_l_5_18))) (LevelN_append (LevelN_append s21_l_5_19 (LevelN_append s21_l_5_20 s21_l_5_21)) (LevelN_append (LevelN_append s21_l_5_22 s21_l_5_23) (LevelN_append s21_l_5_24 s21_l_5_25))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_5_26 (LevelN_append s21_l_5_27 s21_l_5_28)) (LevelN_append s21_l_5_29 (LevelN_append s21_l_5_30 s21_l_5_31))) (LevelN_append (LevelN_append s21_l_5_32 (LevelN_append s21_l_5_33 s21_l_5_34)) (LevelN_append (LevelN_append s21_l_5_35 s21_l_5_36) (LevelN_append s21_l_5_37 s21_l_5_38)))) (LevelN_append (LevelN_append (LevelN_append s21_l_5_39 (LevelN_append s21_l_5_40 s21_l_5_41)) (LevelN_append s21_l_5_42 (LevelN_append s21_l_5_43 s21_l_5_44))) (LevelN_append (LevelN_append s21_l_5_45 (LevelN_append s21_l_5_46 s21_l_5_47)) (LevelN_append (LevelN_append s21_l_5_48 s21_l_5_49) (LevelN_append s21_l_5_50 s21_l_5_51))))))
def s21_x_5 := toC16 s21_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_5 : 411 = s21_d_5.length := by decide +kernel
def s21_d_6_0 : List (List Nat) := [[w3,w7,w2,w17,w31],[w3,w4,w2,w186,w31],[w3,w4,w2,w17,w31,w103],[w3,w4,w2,w17,w103],[w14,w3,w4,w15,w17,w31],[w14,w3,w4,w2,w17,w31,w34],[w11,w3,w4,w2,w15,w17,w31],[w11,w3,w4,w15,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_0 : LevelN true s21_T 6 s21_d_6_0 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 155 [17653060372191537286,17770650424162911245,11332429458572992421,6875412680880164340,3182991341346725386,3316962940478816834,7531707431137444354,9080035424426036224,13835316991526733446,16180339447220405961,11347940767046892929,15789070603978415131,19211624951902396,17600312535978086643,1085246513466027488]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_1 : List (List Nat) := [[w3,w4,w2,w15,w17,w37,w31],[w227,w3,w4,w2,w15,w17,w31],[w3,w4,w2,w15,w17,w31,w34],[w80,w3,w4,w2,w15,w17,w31],[w10,w3,w2,w15,w17,w31],[w10,w3,w2,w17,w31],[w3,w2,w15,w17,w26,w31],[w3,w4,w15,w17,w219,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_1 : LevelN true s21_T 6 s21_d_6_1 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 186 [2240610100393789173,2026501037883457563,810546752120140303,194454071920407311,13699751956594807810,11519961367023633402,4603802587644927503,3451720032752435967,2521093648763790577,5740852139362398495,10812954678615407011,11225989304397365195,15127626107647411961,12790103298790320587,17294012788029661084,9579684916242464929,373518462396334719,18383538601943045679,18016550210105642900,4674459336344338612,5697062603335984120,17297568819719507996,65]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_2 : List (List Nat) := [[w154,w3,w4,w15,w17,w31],[w3,w4,w2,w15,w17,w31,w23],[w3,w4,w15,w17,w31,w23],[w135,w3,w4,w15,w17,w31],[w3,w4,w2,w190,w15,w31],[w3,w4,w2,w15,w17,w258,w31],[w3,w4,w2,w17,w258,w31],[w179,w3,w4,w2,w15,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_2 : LevelN true s21_T 6 s21_d_6_2 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 186 [1031043913165348672,17350679688858312478,9220259881826648196,5718205870488159732,2606215700983775239,17415209405548019456,10877370895831076502,6891340308172861320,3108995720543168500,531215791750587426,16589432160781312,16147639213343376048,657244219918809073,1005877170310512384,17294076493195572732,6911319031601790865,18019745911514583800,17518450725272174442,12103335998771360758,7866349219746894320,17586452370214758751,3992361881631314]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_3 : List (List Nat) := [[w179,w3,w4,w2,w15,w31],[w179,w3,w4,w2,w17,w31],[w179,w3,w4,w2,w31],[w3,w4,w2,w15,w17,w31,w104],[w3,w4,w2,w17,w31,w104],[w73,w3,w4,w2,w15,w17,w31],[w73,w3,w4,w2,w17,w31],[w3,w4,w2,w15,w17,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_3 : LevelN true s21_T 6 s21_d_6_3 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 214 [67836066256613626,18044422231940985072,9171016659605196580,11601294335593149367,17365901470386879027,18095184877211033826,17501164512698040352,16713437913206947943,12637646329848964608,7684895239301970697,4315006579306729376,806024420608312928,18024242502146702383,2590339991585623994,10446398291126824706,1096924721984376669,13785291950050381305,1220720770630547451,3116224858982904173,17680870429383983679,17519004934781755346,17356611566576496550,17491258758854198772,9211262495295696806,17685369588552513012,1171488266075721505,6876291903952121919,3068]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_4 : List (List Nat) := [[w11,w3,w4,w2,w17,w189,w31],[w3,w4,w2,w17,w189,w31],[w264,w3,w4,w2,w17,w31],[w11,w3,w4,w2,w17,w31,w74],[w3,w4,w2,w17,w31,w74],[w62,w3,w4,w2,w17,w31],[w11,w12,w3,w4,w17,w31],[w11,w3,w4,w2,w17,w37,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_4 : LevelN true s21_T 6 s21_d_6_4 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 134 [288249006630633743,12960005135941873921,2359620071389663245,17447190353721159791,4774870175180857869,15172586618420912192,7634005027140679922,11472532157721458335,2500266519147006198,5025753778561007547,1347760273862372420,16083464658966628031,4102788606496623936,10305379440068084740,6]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_5 : List (List Nat) := [[w11,w3,w4,w2,w17,w31,w34],[w11,w3,w2,w17,w26,w31],[w11,w3,w4,w2,w17,w31,w23],[w11,w3,w4,w2,w17,w31,w51],[w3,w4,w2,w17,w31,w272],[w12,w3,w4,w2,w17,w31,w34],[w80,w12,w3,w4,w2,w17,w31],[w12,w3,w4,w17,w31,w23]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_5 : LevelN true s21_T 6 s21_d_6_5 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 127 [17368923626087853122,12690568778364809243,779249450340538255,15780618245229275376,4774574415929870479,4777177632632340959,17332378659256746095,39637579600727931,1153486851289921120,17735222760716632080,15276971974355173259,13775387568336546571,17460821785594841]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_6 : List (List Nat) := [[w227,w3,w4,w2,w37,w31],[w3,w4,w2,w17,w37,w31,w34],[w80,w3,w4,w2,w17,w37,w31],[w3,w2,w37,w26,w31],[w3,w4,w2,w37,w219,w31],[w3,w4,w2,w17,w37,w258,w31],[w42,w3,w4,w2,w17,w37,w31],[w42,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_6 : LevelN true s21_T 6 s21_d_6_6 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 138 [17514862611332652817,10456784166077928635,2421561725270564287,472774541969956673,13833745152310858001,932262435895372028,6895106619639733744,17519530295482381507,2158907995221774147,16069969443444209010,16158054626185052496,2440774797008236609,17352092359033429771,2670057339989860140,17442442478315786463,5827385510314623517,11288066]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_7 : List (List Nat) := [[w3,w4,w2,w17,w37,w31,w23],[w3,w4,w2,w37,w31,w51],[w3,w4,w2,w17,w37,w31,w24],[w3,w4,w2,w17,w31,w24],[w35,w3,w4,w2,w17,w37,w31],[w35,w3,w4,w2,w17,w31],[w227,w3,w4,w2,w265,w17,w31],[w3,w4,w2,w265,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_7 : LevelN true s21_T 6 s21_d_6_7 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 159 [733872289117697231,7889447239916385999,11475398071048339343,14915955247787069249,11466382568789045446,2160987923432999970,8039802678615602482,1989293576450994372,11185168628821111871,3593591884238093007,17312364677861240078,17456325941115427788,17519303869605256988,3755421776077608205,17993357283315224463,7070076049624599768,4908349287722655307,12389420253016167583,16084132038720163312,16097023911884961360,1154503830755346241,11825888362120634864,2]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_8 : List (List Nat) := [[w227,w3,w4,w2,w17,w31,w33],[w3,w4,w2,w17,w31,w33],[w64,w3,w4,w2,w17,w31],[w227,w3,w4,w2,w17,w31,w34],[w227,w154,w3,w4,w2,w31],[w227,w3,w4,w2,w17,w31,w23],[w80,w3,w4,w2,w17,w34],[w3,w2,w17,w26,w31,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_8 : LevelN true s21_T 6 s21_d_6_8 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 167 [13528729846404107199,8434663422633841729,3985931098895890207,13637427180063903967,17073271528497347825,1952786643417374192,5899438284000740572,5423542596830707777,2158866841021139932,5329553930554838837,311275076596854784,6480773450867798288,5899520688967130608,2157599283678928710,16089481162162643589,795881432225565265,8691796767118479839,568893901769743223,17805960911746101341,4545853797778785821,16093373703482579732,17681659165545550689,2427134905640477]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_9 : List (List Nat) := [[w81,w3,w2,w17,w31,w34],[w81,w3,w2,w17,w31],[w3,w4,w2,w17,w219,w31,w34],[w154,w3,w4,w2,w17,w31,w34],[w3,w4,w2,w17,w34,w23],[w3,w4,w278,w2,w17,w31,w34],[w3,w4,w2,w17,w31,w34,w104],[w279,w3,w4,w2,w17,w31,w34]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_9 : LevelN true s21_T 6 s21_d_6_9 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 158 [7052368074702873055,13569872803086710713,18114004417385459942,16133615689207367197,16107976317528489825,7713271728040882545,8205337647853461371,2159038276300119540,7749417454915411831,17541419376617130763,10030956700621573003,17974393377701694315,7740292528243189533,8205443201019644683,17324506395788194299,17806652583962466077,8205379652307918320,1333592221522861562,16087466722255405535,2157418515124929665,7052455988076153829,108613843607924922,8570956479585485279,14520132719913501151,13484282380543868929,10447173181091774943,9358400989549060575,12742649830415529978,16096634243108052466,62308420961]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_10 : List (List Nat) := [[w120,w3,w4,w2,w17,w31,w34],[w120,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w34,w51],[w3,w4,w2,w17,w31,w34,w24],[w223,w3,w4,w2,w17,w31,w34],[w223,w3,w4,w2,w17,w31],[w80,w3,w4,w2,w134,w17,w31],[w3,w4,w2,w134,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_10 : LevelN true s21_T 6 s21_d_6_10 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 168 [8655353755195732034,14479919567282765695,18411242023282490511,2158085296873395997,13478444416717938513,2457799895706361787,1948696472393948660,17734595553635885535,16138071479359834891,1951063453885919377,11462805759801761265,17847890528462839287,1979646456052537629,4784544603805643679,4176123141830866865,10511255516344361243,17983399993026672568,2144190177855199005,9358260251962487919,5899438717170315768,5445378940520494025,18117747745387192356,16120339883317719990,13186137149593746577,3110591091587538756,11664087867999756767,12876378069585763827,34]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_11 : List (List Nat) := [[w80,w3,w4,w297,w2,w17,w31],[w80,w3,w4,w2,w17,w97,w31],[w3,w4,w2,w17,w97,w31],[w80,w3,w2,w17,w26,w31],[w80,w3,w4,w2,w17,w219,w31],[w80,w154,w3,w4,w2,w17,w31],[w3,w2,w17,w26,w53,w31],[w163,w3,w2,w17,w26,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_11 : LevelN true s21_T 6 s21_d_6_11 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 148 [2160128989837606955,911167421092744042,4338291041852410684,3034845931148014531,11174750934974209520,1167556630884610379,5425564445176144351,11482949656915080465,17633695492246245240,1121923485397666333,17294994777080111583,9723553765700983325,6818976868403552735,3388126518136921886,15182161376378478343,2161342851764133373,6294657839631660363,8871511243315339013,17920350089815913669,6818976870939736605,12330281118916009813,27477]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_12 : List (List Nat) := [[w154,w3,w2,w26,w31],[w3,w2,w17,w26,w164,w31],[w3,w2,w17,w26,w31,w23],[w3,w2,w26,w31,w51],[w3,w2,w17,w26,w31,w85],[w3,w4,w17,w219,w31,w23],[w3,w4,w2,w17,w31,w94]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_12 : LevelN true s21_T 6 s21_d_6_12 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 262 [216472948984372992,9579966520355717888,17697772144452128768,725020295182802848,16091362409694889262,1305463521497013937,17811731157357370864,5787935105339219832,3178970141975232991,17564565746747396096,2157319811426110493,2158138316650575845,126628396736307308,558973502427170590,13970038629336092688,12402338587397684345,4259830239681900544,8606486500313051615,2158420267326226911,2157501427268837340,33504051487330348,6292968068737978847,8222993551900226933,2159236456458690037,15123010711550287661,13969896729767698259,795823721583599363,733809453311554901,2158103646363677151,16175940362536157277,2386943455532224529,2157337403594899985,9015630779351359431,27881361684427520,172751915392496]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_13 : List (List Nat) := [[w3,w204,w4,w2,w17,w31],[w298,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w195],[w154,w3,w4,w17,w31,w23],[w154,w3,w4,w2,w31,w51],[w75,w3,w4,w2,w17,w31,w23],[w75,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w23,w104]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_13 : LevelN true s21_T 6 s21_d_6_13 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 238 [9363059620217644544,2159666365553936415,1877577736948552637,16071144550188916210,15122821268776029105,1229482978393128974,290027320974975232,16072870985661805598,16275814928836648561,9476530194511425664,16068844574266695936,3521535641744051665,5759286015425634058,6921383773810335231,16275745182905789702,1215110900683374611,16068948070093684769,15922598863869760129,16081794488534371791,16069506948918220257,5196574182906791905,17393147240906285535,297838734249074205,1244328433033535297,17600455330217590850,2157473554106369045,13717839249248673628,6907991798213123573,67]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_14 : List (List Nat) := [[w62,w3,w4,w2,w17,w31,w23],[w63,w3,w4,w2,w17,w31,w23],[w63,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w23,w51],[w3,w4,w2,w17,w31,w23,w94],[w69,w3,w4,w2,w17,w31,w23],[w69,w3,w4,w2,w17,w31],[w3,w299,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_14 : LevelN true s21_T 6 s21_d_6_14 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 154 [2454147195976445739,16133571178267341504,2322974307349036769,2306424238516334850,17712622278696488397,13970110852661867805,2157754045943381206,18401434088694070543,12685266988984897309,2163334963670408960,1365117353198805471,16073365770975960848,1197145993218225121,17785242196353548832,5700981026333867805,1306388930768355487,17295897416281215455,17338012875609834781,3110665793187126301,12876371881623697539,5113890]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_15 : List (List Nat) := [[w300,w3,w4,w2,w17,w31],[w3,w201,w2,w17,w31],[w93,w3,w4,w2,w17,w31,w51],[w93,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w51,w24],[w64,w3,w4,w2,w17,w31,w51],[w28,w3,w4,w2,w17,w31,w51],[w28,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_15 : LevelN true s21_T 6 s21_d_6_15 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 171 [5101735063880448,21307299471866657,5827462216273651846,7523228839492759740,500426593838013960,16075913268475797778,4558729465762367473,17428719671884848631,4765442825119538681,4652015276610622497,4919634985716420084,2158175159279902943,6683868942449106766,5436404340972319199,16131645326675872988,2962797698914328001,7205409621104522815,13830305898244330395,16104165423537332480,17843215532873545456,9042660832564968825,2045899231]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
def s21_d_6_16 : List (List Nat) := [[w3,w4,w2,w17,w31,w51,w94],[w251,w3,w4,w2,w17,w31,w51],[w251,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6_16 : LevelN true s21_T 6 s21_d_6_16 := levelStep_fast (nl := 411) (nx := s21_x_5) (decHints s21_P 54 [17298001614677791199,17424953629217259293,4651406919420829213,17366688527725626079,16093065651536483853,6980316145726469472,16103728917420974626,16079554859348461105,2615086548320]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_d_6 : List (List Nat) := ((((s21_d_6_0 ++ s21_d_6_1) ++ (s21_d_6_2 ++ s21_d_6_3)) ++ ((s21_d_6_4 ++ s21_d_6_5) ++ (s21_d_6_6 ++ s21_d_6_7))) ++ (((s21_d_6_8 ++ s21_d_6_9) ++ (s21_d_6_10 ++ s21_d_6_11)) ++ ((s21_d_6_12 ++ s21_d_6_13) ++ (s21_d_6_14 ++ (s21_d_6_15 ++ s21_d_6_16)))))
set_option maxRecDepth 16384 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s21_l_6_0 s21_l_6_1) (LevelN_append s21_l_6_2 s21_l_6_3)) (LevelN_append (LevelN_append s21_l_6_4 s21_l_6_5) (LevelN_append s21_l_6_6 s21_l_6_7))) (LevelN_append (LevelN_append (LevelN_append s21_l_6_8 s21_l_6_9) (LevelN_append s21_l_6_10 s21_l_6_11)) (LevelN_append (LevelN_append s21_l_6_12 s21_l_6_13) (LevelN_append s21_l_6_14 (LevelN_append s21_l_6_15 s21_l_6_16)))))
def s21_x_6 := toC16 s21_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_6 : 130 = s21_d_6.length := by decide +kernel
def s21_d_7_0 : List (List Nat) := [[w14,w3,w4,w2,w17,w31],[w3,w4,w2,w15,w17,w31],[w11,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_0 : LevelN true s21_T 7 s21_d_7_0 := levelStep_fast (nl := 130) (nx := s21_x_6) (decHints s21_P 209 [3683397728675621888,2310661136812347872,470734058702081280,7485031241642074141,130792108165302376,1092984749651172492,4227484406923378928,18143519329641739179,12302157126380990672,16208504539562413227,7999165959461907712,4589722445767897372,17302584517857427961,193708591909912483,11280459001080568576,1212018978921058475,12879120607609757476,2236539417156046541,843567259604742159,12748805451089448376,13474857144327978701,196089072]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_1 : List (List Nat) := [[w12,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w37,w31],[w227,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_1 : LevelN true s21_T 7 s21_d_7_1 := levelStep_fast (nl := 130) (nx := s21_x_6) (decHints s21_P 194 [1288082272136768256,9664725792208196320,1367918775410810984,605847264288297551,13858918305022349150,877662132056941558,13911712432760418863,3840528373261750036,1463407423456103500,1104771708006367249,17371807703541776134,9165660110876381540,2223992138424394225,59096722639355957,3406180657754362097,359449995718586870,2252784156055499025,2149867749466561799,16245029853375967006,1]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_2 : List (List Nat) := [[w3,w4,w2,w17,w31,w34],[w80,w3,w4,w2,w17,w31],[w3,w2,w17,w26,w31],[w3,w4,w2,w17,w219,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_2 : LevelN true s21_T 7 s21_d_7_2 := levelStep_fast (nl := 130) (nx := s21_x_6) (decHints s21_P 256 [17577565960624868219,2171213853997773103,12803935710238401117,2453091921585480944,808308931100882866,15344642559510793995,5696947022630691355,2470223635540804094,12911562781981024351,13988845795641810705,12625261301965130547,17689880607934201664,12953017875851048098,17632242679201120432,12952953261671101457,809598933145793472,2646761329543733835,1391349502368084062,6891905280122418449,361043340951675252,1231592734959535023,25226756524196597,300462776516653,3602124195687952445,3476235619721410175,11093942534646307312,1153070969517048289,144125629175030017]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_3 : List (List Nat) := [[w154,w3,w4,w2,w17,w31],[w3,w4,w2,w17,w31,w23],[w135,w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_3 : LevelN true s21_T 7 s21_d_7_3 := levelStep_fast (nl := 130) (nx := s21_x_6) (decHints s21_P 205 [3484361148743938048,6846035491141189760,63314301335765000,12897552787573775888,5900126666945061101,949978119682463832,14996523938143473920,17329574353621193210,12673958530323194004,17788443724336834551,4248495728397496469,6572355335634312027,15199798207333118734,1162534600503729696,2501182790743619759,13777911502336480,16145442198679242232,16208718969755009554,4468101267536748068,81920546]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7_4 : List (List Nat) := [[w3,w4,w2,w17,w31,w51]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_7_4 : LevelN true s21_T 7 s21_d_7_4 := levelStep_fast (nl := 130) (nx := s21_x_6) (decHints s21_P 76 [1225347645230330037,4549234166563149391,7130921363644082160,1202760514232056239,5814344283202656127,1090459001156579507,12610246048296739367,4804939429782523]) s21_cfg s21_l_6 s21_n_6 rfl (by decide +kernel)
def s21_d_7 : List (List Nat) := ((s21_d_7_0 ++ s21_d_7_1) ++ (s21_d_7_2 ++ (s21_d_7_3 ++ s21_d_7_4)))
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := (LevelN_append (LevelN_append s21_l_7_0 s21_l_7_1) (LevelN_append s21_l_7_2 (LevelN_append s21_l_7_3 s21_l_7_4)))
def s21_x_7 := toC16 s21_d_7
theorem s21_n_7 : 14 = s21_d_7.length := rfl
def s21_d_8 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_8 : LevelN true s21_T 8 s21_d_8 := levelStep_fast (nl := 14) (nx := s21_x_7) (decHints s21_P 31 [2025803826645086691,1505165714864770081,1086137997030592509,541]) s21_cfg s21_l_7 s21_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T : Nat := 18379489219460534288
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,17,25),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
def s22_Z : List SliceD := [(6148914691236517205,4,[1,3,2,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[4,12,16,20,24,25],[0,5,6,8,13,17,18])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,4096,65536,1048576,16777216,33554432]
def s22_QM : List Nat := [1,32,64,256,8192,131072,262144]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 127 6 7 128 34630287489 4398046511103 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w3,w4,w2,w17,w31]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def stop_T : Nat := 3617510882223106560
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,16,18),(2,18,22),(3,1,9),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (4294901760,6,[2,1,0,3],false) := mkSlice (w := 16) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4919131752989213764,6,[3,4,2,5],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (252645135,6,[1,4,0,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (361700864190383365,5,[3,1,4,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (868082074056920076,6,[4,3,5,0],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (14757395258967641292,9,[4,2,3,0,5],false) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (4222189076152335,7,[1,0,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (3435973836,6,[2,4,0,3],false) := mkSlice (w := 2) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (23925738098196565,7,[1,2,4,5],false) := mkSlice (w := 0) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (4294967295,7,[2,1,4,0,3],false) := mkSlice (w := 0) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (6148914691236517205,8,[3,1,4,2,5],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (281470681808895,6,[1,2,3,0,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1085086035472220160,7,[1,3,0,5],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (6148914689804861440,4,[2,4,3,1],true) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1085102592571150095,9,[1,4,3,5,0],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (18446462603027742720,9,[1,2,3,0,5],false) := mkSlice (w := 16) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,2,3,4,1],true) := mkSlice (w := 32) stop_B s22_B s22_L (by decide +kernel)
def stop_Z : List SliceD := [(4294901760,6,[2,1,0,3],false),(4919131752989213764,6,[3,4,2,5],false),(252645135,6,[1,4,0,3],false),(361700864190383365,5,[3,1,4,5],false),(868082074056920076,6,[4,3,5,0],false),(14757395258967641292,9,[4,2,3,0,5],false),(4222189076152335,7,[1,0,4,5],false),(3435973836,6,[2,4,0,3],false),(23925738098196565,7,[1,2,4,5],false),(4294967295,7,[2,1,4,0,3],false),(6148914691236517205,8,[3,1,4,2,5],false),(281470681808895,6,[1,2,3,0,5],false),(1085086035472220160,7,[1,3,0,5],false),(6148914689804861440,4,[2,4,3,1],true),(1085102592571150095,9,[1,4,3,5,0],false),(18446462603027742720,9,[1,2,3,0,5],false),(18446744069414584320,5,[0,2,3,4,1],true)]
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
  exact absurd hs (by simp)
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,0,2),(1,4,3)]),(2,[(0,0,1),(3,2,3)]),(2,[(0,0,1)]),(3,[(0,1,2)]),(4,[(3,2,3)]),(4,[(1,2,3)]),(5,[(1,1,3)]),(6,[(0,0,2),(1,0,1)]),(7,[(1,0,2)]),(8,[(0,1,3)]),(3,[]),(9,[(1,0,3)]),(8,[(0,0,2),(2,1,3)]),(5,[(1,3,4),(1,1,3)]),(8,[(2,0,2),(2,1,3)]),(2,[(2,0,2),(0,0,1)]),(10,[]),(1,[(1,2,3)]),(2,[]),(11,[(1,1,3)]),(12,[(1,0,2)]),(12,[]),(13,[]),(7,[(1,0,2),(0,4,1)]),(1,[(1,1,3),(2,4,2)]),(2,[(0,0,1),(0,0,2)]),(12,[(1,2,3),(0,4,0)]),(12,[(2,0,2)]),(14,[(1,3,4),(3,3,4)]),(14,[]),(7,[(3,0,1),(2,4,2)]),(10,[(3,3,4)]),(14,[(0,3,4),(1,3,4)]),(8,[]),(8,[(2,1,3)]),(15,[(1,3,4),(1,1,3)]),(14,[(1,3,4)]),(16,[(1,0,1)]),(6,[(0,1,3)]),(14,[(2,0,4),(2,3,4)]),(10,[(1,3,4),(0,1,2)]),(14,[(0,0,1),(1,3,4)]),(6,[(0,0,2),(1,1,3)]),(8,[(0,0,2),(1,1,3)]),(6,[(2,0,2),(1,1,3)]),(2,[(2,0,1)]),(3,[(2,1,2)]),(8,[(2,0,2),(1,1,3)]),(2,[(0,0,2)]),(6,[(1,1,3),(0,4,0)]),(8,[(1,1,3),(0,4,0)]),(14,[(2,0,3),(1,5,4)]),(8,[(2,0,1),(2,4,3)]),(14,[(2,1,4),(2,3,4)]),(2,[(0,1,2)]),(10,[(1,3,4),(0,5,2)]),(6,[(1,1,3),(0,4,2)]),(8,[(1,1,3),(0,4,2)]),(14,[(2,1,3),(1,5,4)]),(8,[(3,1,2),(2,4,3)]),(6,[(2,1,3),(3,4,0)]),(8,[(2,1,3),(3,4,0)]),(6,[(2,1,3),(3,4,2)]),(8,[(2,1,3),(3,4,2)]),(10,[(3,3,4),(3,5,2)]),(6,[(3,1,3),(3,4,2)]),(8,[(3,1,3),(3,4,2)]),(10,[(1,3,4)]),(6,[(1,1,3)]),(8,[(1,1,3)]),(8,[(3,1,3)]),(15,[(1,1,3)]),(5,[(1,3,4)]),(5,[]),(0,[]),(15,[(1,3,4)]),(7,[]),(14,[(1,2,3)]),(5,[(1,2,4)]),(15,[(1,2,4)]),(15,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,18,25,32,33,35,37,38,44,46,48,49,52,57,60],[0,1,2,3,4,5,6,12,14,16,17,19,20,22,24,26,27,28,34,40,50,54,56,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,8192,262144,33554432,4294967296,8589934592,34359738368,137438953472,274877906944,17592186044416,70368744177664,281474976710656,562949953421312,4503599627370496,144115188075855872,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,16,32,64,4096,16384,65536,131072,524288,1048576,4194304,16777216,67108864,134217728,268435456,17179869184,1099511627776,1125899906842624,18014398509481984,72057594037927936,576460752303423488]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 82 82 16777215 17 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,16777217]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[9,12,34,0,17,11,22,7,10,19,4,30,20,14,37,23],[74,35,36,29,39,75,15,18,32,83,84,77,13,82,3,85],[6,68,70,73,27,69,78,79,86,71,88,89,93,101,41,65],[87,90,91,92,94,95,100,46,47,72,76,80,81,5,96,97],[98,99,102,103,104,105,44,51,66,28,31,33,38,48,53,60],[61,62,67,1,2,8,16,21,24,25,26,40,42,43,45,49],[50,52,54,55,56,57,58,59,63,106,64,107,108,109,110,111],[112]]
def stop_d_4 : List (List Nat) := [[w4,w15,w301,w302,w303],[w304,w305,w306,w17,w307],[w304,w3,w305,w17,w308],[w309,w310,w15,w311,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 4 = stop_d_4.length := rfl
def stop_d_5_0 : List (List Nat) := [[w312,w4,w15,w302,w31,w303],[w313,w4,w15,w17,w31,w303],[w314,w4,w315,w17,w31,w303],[w310,w313,w4,w15,w17,w303],[w314,w310,w4,w315,w17,w303],[w314,w310,w316,w15,w17,w303],[w305,w306,w15,w17,w31,w307],[w304,w4,w306,w17,w307,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 3 [963267]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1 : List (List Nat) := [[w318,w4,w306,w15,w17,w307],[w310,w305,w306,w15,w17,w307],[w3,w310,w305,w315,w17,w307],[w304,w3,w4,w17,w308,w317],[w304,w3,w310,w305,w17,w307],[w3,w310,w305,w15,w17,w308],[w319,w310,w4,w15,w17,w307],[w320,w3,w310,w4,w15,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 5 [1082263337963]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2 : List (List Nat) := [[w309,w310,w305,w15,w17,w307],[w3,w310,w15,w17,w321,w307],[w322,w3,w310,w15,w17,w307],[w310,w323,w306,w15,w17,w307],[w309,w310,w323,w15,w17,w307],[w3,w310,w323,w315,w17,w307],[w3,w310,w15,w17,w311,w307],[w324,w3,w310,w15,w17,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 4) (nx := stop_x_4) (decHints stop_P 11 [14177911800750798879,169833924]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5 : List (List Nat) := (stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 24 = stop_d_5.length := rfl
def stop_d_6_0 : List (List Nat) := [[w4,w15,w302,w31,w303],[w314,w310,w4,w15,w17,w31,w303],[w314,w310,w4,w15,w17,w303],[w314,w325,w4,w15,w17,w303],[w314,w316,w4,w15,w17,w31,w303],[w314,w4,w15,w17,w326,w31,w303],[w327,w3,w310,w15,w17,w307,w317],[w327,w3,w305,w15,w17,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 24) (nx := stop_x_5) (decHints stop_P 63 [1518027776752357344,18113110340593549795,3652597143971712053,13487724332459273664,8072075404278673595,73141023]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := [[w4,w306,w15,w17,w31,w307,w317],[w3,w4,w315,w17,w31,w307,w317],[w318,w3,w4,w15,w17,w31,w307],[w3,w310,w305,w15,w17,w31,w307],[w310,w4,w306,w15,w17,w307,w317],[w3,w310,w4,w315,w17,w307,w317],[w304,w3,w310,w4,w17,w307,w317],[w3,w310,w4,w15,w17,w308,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 24) (nx := stop_x_5) (decHints stop_P 32 [14381150430033464316,14751495300578691951,15110087872931746755,2865877961]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := [[w3,w310,w4,w15,w17,w307,w328],[w318,w3,w310,w4,w15,w17,w307],[w3,w310,w305,w15,w17,w307,w317],[w3,w310,w305,w15,w17,w307],[w329,w3,w4,w15,w17,w31,w307],[w3,w330,w4,w15,w17,w31,w307],[w3,w310,w323,w15,w17,w31,w307],[w3,w310,w323,w15,w17,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 24) (nx := stop_x_5) (decHints stop_P 72 [4369634155180811023,4327035448110050678,15624781532064619723,6919635511782935257,18060233122113500699,7349998813764934688,33672513795368975]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := [[w331,w3,w4,w15,w17,w31,w307],[w3,w313,w4,w15,w17,w31,w307],[w314,w4,w306,w15,w17,w31,w307],[w314,w3,w4,w315,w17,w31,w307],[w3,w310,w313,w4,w15,w17,w307],[w314,w310,w4,w306,w15,w17,w307],[w314,w3,w310,w4,w315,w17,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 24) (nx := stop_x_5) (decHints stop_P 24 [1084113511783547318,3299844731868065727,15182969502314]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := ((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3))
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3))
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 31 = stop_d_6.length := rfl
def stop_d_7_0 : List (List Nat) := [[w4,w332,w15,w17,w31,w303],[w314,w4,w15,w17,w31,w307,w303],[w314,w4,w15,w17,w31,w303],[w3,w4,w15,w302,w31,w307],[w327,w3,w4,w15,w17,w31,w307,w317],[w3,w310,w4,w15,w17,w31,w307,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 31) (nx := stop_x_6) (decHints stop_P 194 [9300367610644136417,17370914958110875948,1165072215714988289,1264165382531672865,16212976253735055684,12784429690316003505,1247503191628781238,10036471000752108881,16935417422465548683,16501504653583462651,7724635507141595954,9621973602411961646,2167007130814028590,2166763058395749344,17800215067575063011,6328618973446142978,13194764969481187659,400225]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := [[w3,w310,w4,w15,w17,w307,w317],[w325,w3,w4,w15,w17,w307,w317],[w3,w305,w4,w15,w17,w31,w307,w317],[w3,w305,w4,w15,w17,w31,w307],[w333,w3,w4,w15,w17,w31,w307],[w334,w3,w4,w15,w17,w31,w307,w317],[w3,w4,w15,w17,w335,w31,w307,w317],[w3,w4,w15,w17,w335,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 31) (nx := stop_x_6) (decHints stop_P 204 [3403897731801955741,3529362178744504322,13862345412991190031,506423772875263759,1088939762271690759,18210811639087774219,31649226614833202,153046666984816861,10665654974659440605,5404410798247034032,7039901356352016752,15042286694160167350,339510822344458961,12805533307403104768,11258439551416027908,3414207298861928779,11743469853028857400,8579200829611021364,12894424875000750875,231428932411011506]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := [[w336,w3,w4,w15,w17,w31,w307],[w3,w323,w4,w15,w17,w31,w307],[w3,w4,w15,w17,w337,w31,w307],[w314,w3,w310,w4,w15,w17,w31,w307],[w314,w3,w310,w4,w15,w17,w307],[w314,w325,w3,w4,w15,w17,w307],[w3,w4,w338,w15,w17,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 31) (nx := stop_x_6) (decHints stop_P 254 [3711238173698771787,14173755141966742002,3688926499198596281,6147501728339201876,17734930652866807071,17318311380467692129,6148504898268758097,3689965645840403759,3846462422917510939,3906082891095011891,1112869611543475043,5926714368826500777,1991505418377363459,11658131276634224384,728490915026373148,126277421153583355,6917638111249828352,15126377289496946381,13839205197236339469,2176048663751360516,13692035579680971161,17807181188932973025,1578962801]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 21 = stop_d_7.length := rfl
def stop_d_8_0 : List (List Nat) := [[w4,w15,w17,w31,w307,w303],[w3,w4,w332,w15,w17,w31,w307],[w3,w4,w15,w17,w31,w307,w317]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 21) (nx := stop_x_7) (decHints stop_P 199 [8871576568613445163,809275461962219806,4926511236357241659,4702051652272725508,13943452206548680881,6044356296824016402,6994409208876110113,1518807356946854241,7782313483606026286,3867585299962203707,7812644489939064515,14254029206254781849,8105754819840496399,15219260008743079243,1712276892009436433,14027723812087377020,17633346098207856583,89482032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := [[w314,w3,w4,w15,w17,w31,w307],[w339,w3,w4,w15,w17,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 21) (nx := stop_x_7) (decHints stop_P 175 [1202664203886085205,2670938110124557652,1105130361208526517,3337423187973748053,1540159283546764651,13646171213396987989,1527615624037018928,16623185568185259345,1241651066793192208,2216089029215089009,8138868061611364881,14046087166763598097,14203823123724365246,1526179193378594510,6164963]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 5 = stop_d_8.length := rfl
def stop_d_9_0 : List (List Nat) := [[w3,w4,w15,w17,w31,w307],[w3,w4,w2,w17,w31,w307,w303],[w340,w3,w4,w2,w17,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 5) (nx := stop_x_8) (decHints stop_P 167 [4912369747519124452,16302597887792127604,3297989245294505681,4810887720166944094,3115131102147707134,10572419695670510050,10113725270837660715,13238247206267071372,2572594085939426275,13826006577996955902,10468932096876215655,10491428973510858160,5382753059906396345,12817817424854845182,10511982076896673994,5402442356824371]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := [[w3,w4,w2,w17,w31,w307,w341],[w342,w3,w4,w2,w17,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 5) (nx := stop_x_8) (decHints stop_P 152 [908357417283133410,13604462025867697084,14756338902164622010,13989782211151638732,11212763074054005291,11222051129541638585,12364952287661833227,17298161998151874987,654198578535115520,13337850861519745371,3076910050689228985,912856474686523902,3718599044408322864,2491865093960735513,78610]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 5 = stop_d_9.length := rfl
def stop_d_10 : List (List Nat) := [[w3,w4,w2,w17,w31,w307]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 5) (nx := stop_x_9) (decHints stop_P 38 [795803154588059060,18108609136616023076,1221146879899795035,27319982293263554]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14829233191486445055
def wit : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 5]⟩, ⟨.not, [16]⟩, ⟨.or, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 32) (p2 := 34) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127584__k13

theorem PEqualNP.Outside.V_meta_127584__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829233191486445055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829233191486445055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127584__k13.upper, PEqualNP.Outside.V_meta_127584__k13.lower⟩
