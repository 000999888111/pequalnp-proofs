import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127259__k13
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
def w0:=0xff00ff00ff00ff00
def w1:=0xcccccccccccccccc
def w2:=0xf0f0f0f0f0f0f0f0
def w3:=0xffffffff00000000
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xffff0000ffff0000
def w6:=0x8888888888888888
def w7:=0xcccccccccccc0000
def w8:=0xffffffffffff0000
def w9:=0x7700770077007700
def w10:=0xcccccccc
def w11:=0xaa00aa00aa00aa00
def w12:=0xff00ff00000000
def w13:=0xfc00fc00fc00f000
def w14:=0xf8f8f8f8f8f8f8f8
def w15:=0x4444444444444444
def w16:=0x8800880088008800
def w17:=0xaaaaaaaa
def w18:=0xffffffffff00ff00
def w19:=0x8888888888880000
def w20:=0xf800f800f800f800
def w21:=0xf000f000f000f00
def w22:=0xff00ff00ff000000
def w23:=0xf000f000f000f000
def w24:=0xffff0000
def w25:=0xcccccccc00000000
def w26:=0x44cc44cc44cc44cc
def w27:=0xfcfcfcfcfcfcf0f0
def w28:=0x88888888
def w29:=0x5500550055005500
def w30:=0xff00ff0000000000
def w31:=0xcc00cc00cc000000
def w32:=0x222222222222aaaa
def w33:=0xcc00cc00cc00cc00
def w34:=0xff00ff0077007700
def w35:=0xaaaa0000aaaa
def w36:=0xcccccccc44444444
def w37:=0xcccc0000cccc
def w38:=0xffffffffaaaaaaaa
def w39:=0xffffffff88888888
def w40:=0xaaaaaaaaaaaa0000
def w41:=0xcccc
def w42:=0xeeeeeeeeeeeeeeee
def w43:=0xcc00cc00cccccccc
def w44:=0xcccccccc88888888
def w45:=0xcccccccccc00cc00
def w46:=0x7777777777770000
def w47:=0xff00ff0055005500
def w48:=0x5555555555550000
def w49:=0xcccc0000cccc0000
def w50:=0xff00ff00ffff0000
def w51:=0x700070007000700
def w52:=0xcc00cc00cccc0000
def w53:=0xffffaaaaffffaaaa
def w54:=0x8f888f888f888f88
def w55:=0xff00ff00
def w56:=0xff88ff88ff88ff88
def w57:=0xcc00cc00cc0ccc
def w58:=0x770077007700ff00
def w59:=0xaa00aa00aaaaaaaa
def w60:=0xf800f800f8f8f8f8
def w61:=0xffffffffaa00aa00
def w62:=0x3ff03ff00000000
def w63:=0x5050505050505050
def w64:=0x7777777700000000
def w65:=0xcccc8888cccc8888
def w66:=0xffffffff0000aaaa
def w67:=0xffffffff77007700
def w68:=0x7474747474747070
def w69:=0x88cc88cc88cc88cc
def w70:=0xbb00bb00bb00bb00
def w71:=0x888800008888
def w72:=0xaa00aa00aa00aa
def w73:=0x4cc04cc04cc04cc
def w74:=0xa0a0a0a0a0a0a0a
def w75:=0x8800880088888888
def w76:=0xaaaaaaaa00000000
def w77:=0xcccccccc0000cccc
def w78:=0xcccccccccccc8888
def w79:=0xffffaaaa
def w80:=0x330033003300ff00
def w81:=0x8888888800000000
def w82:=0xa0a0a0a0a0a0a0a0
def w83:=0xa0f0a0f0a0f0a0f0
def w84:=0xfc00fc00fcfcf0f0
def w85:=0xfc88fc88fc88f888
def w86:=0xffffffff55005500
def w87:=0xfffffffffc00f000
def w88:=0x88008800880088
def w89:=0xcc00cc00cccccc
def w90:=0x4444444444440000
def w91:=0xaa00aa00aa000000
def w92:=0xcccccccc44004400
def w93:=0xe0e0e0e0e0e0e0e0
def w94:=0xeeeeeeeeeeeeaaaa
def w95:=0xff00aa00ff00aa00
def w96:=0xff00ff00aa00aa00
def w97:=0xff00ff00ff88ff88
def w98:=0xffaaffaaffaaffaa
def w99:=0xff000000ff00
def w100:=0xaa00aaaaaaaaaa
def w101:=0x2222222222222222
def w102:=0x5555555500000000
def w103:=0x88aa88aa88aa00aa
def w104:=0xcc44cc44cc44cc44
def w105:=0xdd00dd00dd005500
def w106:=0xf0f0f0f0f8f8f8f8
def w107:=0xf8f0f8f0f8f0f8f0
def w108:=0xf8f8f8f8f800f800
def w109:=0xffff00ffffff0000
def w110:=0xffff8888ffff8888
def w111:=0xffffaaaaffff0000
def w112:=0xffffff00ffff0000
def w113:=0xffffffff88008800
def w114:=0xffffffffff000000
def w115:=0xffff00000000
def w116:=0xcc00cc00cc00cc
def w117:=0xf000f000f000f0
def w118:=0x7ff07ff07000700
def w119:=0x22ff22ff2222aaaa
def w120:=0x303030303030f8f8
def w121:=0x44cc44cc44444444
def w122:=0x77ff77ff77007700
def w123:=0x888888888888cccc
def w124:=0x88ff88ff88888888
def w125:=0x88ff88ff88ff0000
def w126:=0xcc00cc0088008800
def w127:=0xcccc8888cccc0000
def w128:=0xcccccc00cccc0000
def w129:=0xcccccccc88008800
def w130:=0xfcf0fcf0fcf0f0f0
def w131:=0xfcfcfcfcfc00f000
def w132:=0xff00ff0088008800
def w133:=0xffffccccffff0000
def w134:=0xffffff00ffffff00
def w135:=0xffffffff00008888
def w136:=0xcccc0000
def w137:=0xcc00cc0000cccc
def w138:=0x2aa02aa02aa0aaa
def w139:=0x22222222aaaaaaaa
def w140:=0x7400740074007000
def w141:=0xa800a800a800a000
def w142:=0xaf00af00af00af00
def w143:=0xc0c0c0c0c0c0c0c0
def w144:=0xcc008800cc008800
def w145:=0xcccc4444cccc4444
def w146:=0xcfcccfcccfcc0f00
def w147:=0xf000f000f800f800
def w148:=0xf5f0f5f0f5f0f5f0
def w149:=0xfafafafafafafafa
def w150:=0xff005500ff005500
def w151:=0xffffffff2222aaaa
def w152:=0xffffffff44444444
def w153:=0xaa00aa00
def w154:=0xcccc8888
def w155:=0xeeeeaaaa
def w156:=0xffff8888
def w157:=0xff880000ff88
def w158:=0xffaa0000ffaa
def w159:=0xaa00aa00aaaaaa
def w160:=0xf000f0007000700
def w161:=0x3300330033003300
def w162:=0x44444444cccccccc
def w163:=0x44cc44cc44cc0000
def w164:=0x44cc44cc44cccccc
def w165:=0x44ff44ff44444444
def w166:=0x55ff55ff55ff0000
def w167:=0x747474747474f0f0
def w168:=0x7700770077000000
def w169:=0xaaaa0000aaaaaaaa
def w170:=0xaaffaaffaaaaaaaa
def w171:=0xcc00cc00cccc8888
def w172:=0xcccccc00cccccc00
def w173:=0xcccccccc44cc44cc
def w174:=0xee00ee00ee00ee00
def w175:=0xfaaafaaafaaafaaa
def w176:=0xff007700ff007700
def w177:=0xff00ff000000aa00
def w178:=0xff00ff00ff003300
def w179:=0xff00ff00ffccffcc
def w180:=0xff88ff88ff888888
def w181:=0xffff5555ffff0000
def w182:=0xffff7777ffff0000
def w183:=0xffff8888ffff0000
def w184:=0xffffffffcc000000
def w185:=0xffffffffcccc0000
def w186:=0xfffffffff800f800
def w187:=0xcc00cc
def w188:=0x44444444
def w189:=0xcc00cc00
def w190:=0xaa000000aa00
def w191:=0x88008800880888
def w192:=0x88008888888888
def w193:=0xaa00aa88aa88aa
def w194:=0xf0f0f000f0f0f0
def w195:=0xff00aaffffaaaa
def w196:=0xc0c0c0c0c0c0c0c
def w197:=0xf00ff000f00ff00
def w198:=0x22aa22aa22aaaaaa
def w199:=0x3030303030303030
def w200:=0x33332222ffffaaaa
def w201:=0x44cc44cc44004400
def w202:=0x5000500050005000
def w203:=0x7777770077777700
def w204:=0x7777777777007700
def w205:=0x7777777788888888
def w206:=0x7788778877887788
def w207:=0x8800880088000000
def w208:=0x8888880088888800
def w209:=0x8888888888008800
def w210:=0x88cc88cc88cc0000
def w211:=0xa2a2a2a2a2a2a2a2
def w212:=0xaa00aa00aa00ff00
def w213:=0xaa00aa00aa88aa88
def w214:=0xaaaa8888aaaa0000
def w215:=0xaaaaaa00aaaaaa00
def w216:=0xaaaaaaaa22222222
def w217:=0xaaaaaaaaaa00aa00
def w218:=0xaafaaafaaafaaafa
def w219:=0xbabababababababa
def w220:=0xbb00bb00bb00ff00
def w221:=0xbb33bb33bb330000
def w222:=0xbb88bb88bb88ff88
def w223:=0xc4c4c4c4c4c4c4c4
def w224:=0xcc44cc4444444444
def w225:=0xcc44cc44cc444444
def w226:=0xcccc4444cccc0000
def w227:=0xcccccccccc000000
def w228:=0xcececececececece
def w229:=0xdcdcdcdcdcdcdcdc
def w230:=0xdddddddddd005500
def w231:=0xee00ee00ee00aa00
def w232:=0xee00ee00eeeeaaaa
def w233:=0xf0c0f0c0f0c0f0c0
def w234:=0xf0f00000f0f00000
def w235:=0xf0f0f0f0fafafafa
def w236:=0xf2f2f2f2f2f2f2f2
def w237:=0xf8f8f8f8f8f8f0f0
def w238:=0xfc00f800fc00f000
def w239:=0xfcfcfcfcfcfcfcfc
def w240:=0xff000000ff000000
def w241:=0xff008800ff008800
def w242:=0xff00ff0000005500
def w243:=0xff00ff0033003300
def w244:=0xff00ff0044004400
def w245:=0xff44ff4444444444
def w246:=0xff88ff8888888888
def w247:=0xffccff00cccc0000
def w248:=0xffccffccffccffcc
def w249:=0xffff4444ffff4444
def w250:=0xffff7700ffff7700
def w251:=0xffffffff0000cccc
def w252:=0xffffffffcc00cc00
def w253:=0xcc0ccc
def w254:=0xcccccc
def w255:=0x77007700
def w256:=0x88008800
def w257:=0xf800f800
def w258:=0x22220000aaaa
def w259:=0xaaaa0000eeee
def w260:=0xff000000ffcc
def w261:=0xcc00cc00000000
def w262:=0xcc00cc44cc44cc
def w263:=0xcc00cc88cc88cc
def w264:=0xcc00cccccccccc
def w265:=0xcc04cc00cc0ccc
def w266:=0xcc44cc00cc44cc
def w267:=0xcc88cc00cc88cc
def w268:=0xee00ee00ee00ee
def w269:=0xff0088ffff8888
def w270:=0xaaa0aaa0aaa0aaa
def w271:=0xace0ace0ace0ace
def w272:=0xe0e0e0e0e0e0e0e
def w273:=0xf000f00afaaafaa
def w274:=0x22aa22aa22aa22aa
def w275:=0x23ff23ff2222aaaa
def w276:=0x30f830f830f8f8f8
def w277:=0x3300330077007700
def w278:=0x33003300bb00bb00
def w279:=0x3300770033007700
def w280:=0x3300bb003300bb00
def w281:=0x33330000ffff0000
def w282:=0x33ff33ff3300ff00
def w283:=0x4400440044004400
def w284:=0x4444cccc44444444
def w285:=0x44cc44cc44cc4ccc
def w286:=0x50f050f050f050f0
def w287:=0x5500550055445544
def w288:=0x5544554455445544
def w289:=0x5555444455550000
def w290:=0x5555555588888888
def w291:=0x5f005f005f005f00
def w292:=0x6666666666662222
def w293:=0x74fc74fc74fc70f0
def w294:=0x7700770077003300
def w295:=0x77777777aaaaaaaa
def w296:=0x8800880088008000
def w297:=0x8888000088888888
def w298:=0x8888880088880000
def w299:=0x88888888cccccccc
def w300:=0x8888cccc88888888
def w301:=0x8888ffff88888888
def w302:=0x88cc88cc88888888
def w303:=0x8a8a8a8a8a8a8a8a
def w304:=0x8b008b008b008f00
def w305:=0x8c8c8c8c8c8c8c8c
def w306:=0xa000a000a000a000
def w307:=0xaa00aa00aaaa0000
def w308:=0xaa22aa22aa22a222
def w309:=0xaa22aa22aa22aa22
def w310:=0xaa88aa0088880000
def w311:=0xaaaaaaaaeeeeeeee
def w312:=0xaaaaffffaaaaaaaa
def w313:=0xaeaeaeaeaeaeaeae
def w314:=0xb0b0b0b0b0b0b0b0
def w315:=0xbbaabbaabbaabbaa
def w316:=0xbbaabbaabbaaffaa
def w317:=0xbbbbbbbb00000000
def w318:=0xc0f0c0f0c0f0c0f0
def w319:=0xc444c444c444c444
def w320:=0xc4c0c4c0c4c0c4c0
def w321:=0xcc00cc0044004400
def w322:=0xcc00cc00cc008800
def w323:=0xcc40cc40cc40cc40
def w324:=0xcc88cc88cc888888
def w325:=0xcc88cc88cc88cc88
def w326:=0xcccc0000cccccccc
def w327:=0xcccc4400cccc4400
def w328:=0xcccc8800cccc8800
def w329:=0xcccc888800000000
def w330:=0xcccccccc00004444
def w331:=0xcccccccc00008888
def w332:=0xcccccccc04cc04cc
def w333:=0xccccccccaaaaaaaa
def w334:=0xcccccccccc008800
def w335:=0xcccceeee0000aaaa
def w336:=0xcf00cf00cf000700
def w337:=0xcf00cf00cf00cf00
def w338:=0xd0d0d0d0d0d0d0d0
def w339:=0xdddd5555cccc0000
def w340:=0xeaeaeaeaeaeaeaea
def w341:=0xeeeeaaaacccc0000
def w342:=0xeeeeeeeeaaaaaaaa
def w343:=0xf000f000faaafaaa
def w344:=0xf030f030f030f030
def w345:=0xf0a0f0a0f0a0f0a0
def w346:=0xf0f0f0f050505050
def w347:=0xf4f4f4f4f4f4f4f4
def w348:=0xf500f500f500f500
def w349:=0xf8f0f8f0f8f8f8f8
def w350:=0xf8fff8fff8f8f8f8
def w351:=0xfc00fc00fcccfccc
def w352:=0xfcfcf8f8fcfcf0f0
def w353:=0xfcfcfcf0fcfcf0f0
def w354:=0xfcfcfcfcf0f0f0f0
def w355:=0xff00ff0000007700
def w356:=0xff00ff0000008800
def w357:=0xff00ff00bb00bb00
def w358:=0xff00ff00cc000000
def w359:=0xff00ff00ffcc3300
def w360:=0xff00ff8800008888
def w361:=0xff44ff44ff44ff44
def w362:=0xff50ff50ff50ff50
def w363:=0xffff0000ffffcccc
def w364:=0xffffaa00ffffaa00
def w365:=0xffffaaaaffff2222
def w366:=0xffffbbbbffff0000
def w367:=0xffffff00ffff3300

def s0_T : Nat := 16918030148870662856
def s0_R : List Nat := [0,1,2,3]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s0_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_3:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 16918030114510924480
def s1_R : List Nat := [0,1,2,3,4]
def s1_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [64,128,512,2048,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s1_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_4:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_4 : LevelN true s1_T 4 s1_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 5 := lowSearch s1_B s1_l_4 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_2:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 182961526633267850
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,512]
def s3_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 4095 4 12 4096 68736258049 281474976710655 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_3:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w211,w1],[w4,w223]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w74,w4,w1],[w196,w4,w1],[w82,w4,w1],[w4,w143,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [1]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1302]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w1,w93],[w229,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w101,w1,w2],[w63,w1,w2],[w82,w1,w2],[w1,w42,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x1203]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 2013139751509433328
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (6148914691236517205,3,[2,3,1],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s7_B s2_B s2_L (by decide +kernel)
def s7_Z : List SliceD := [(3689348814741910323,4,[2,3,0],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,3,[2,3,1],false),(18374966859414961920,3,[2,1,0],true)]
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
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(2,1,2)]),(1,[(3,0,2)]),(0,[(3,2,1),(3,3,0)]),(1,[(3,0,2),(1,3,1)]),(0,[(2,0,2)]),(1,[(1,0,1)])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,64,128,256,512,2048,4096]
def s7_QM : List Nat := [1,2,4,8,1024,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s7_d_3:=[[w29,w83,w1,w0],[w29,w1,w148,w0],[w83,w4,w1,w0],[w4,w1,w148,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 4 [0x7676]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 4 = s7_d_3.length := rfl
def s7_d_4:=[[w21,w4,w1,w2,w0],[w63,w4,w1,w2,w0],[w29,w4,w1,w2,w0],[w29,w1,w2,w0],[w11,w1,w2,w0],[w4,w1,w23,w2,w0],[w4,w1,w2,w149,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 4) (nx := s7_x_3) (decHints s7_P 21 [0x118954145a0b301b,0x2b0e20e122]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
theorem s7_n_4 : 7 = s7_d_4.length := rfl
def s7_d_5:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 7) (nx := s7_x_4) (decHints s7_P 22 [0x123b1915b10e0300,0x8224b36e00ba]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 646276407923050744
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s8_B s4_B s4_L (by decide +kernel)
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,64,128,2048]
def s8_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0]]
def s8_d_3:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 3237011625050123500
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s9_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x5e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 774630955838081728
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s10_B s6_B s6_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [64,128,512,2048]
def s10_QM : List Nat := [1,2,4,8,16,32,256,1024,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x5e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 264027556895392682
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s11_B s4_B s4_L (by decide +kernel)
def s11_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,32,128,256,512]
def s11_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_3:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 264251127123070720
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,16,17),(1,12,14),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,6,[1,2,4,3],false) := mkSlice (w := 1) s12_B s7_B s7_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,6,[1,2,4,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[8,9,10,11,14,15,17,19,21,23,24,25],[0,1,2,3,4,5,6,7,12,13,16,18,20,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [256,512,1024,2048,16384,32768,131072,524288,2097152,8388608,16777216,33554432]
def s12_QM : List Nat := [1,2,4,8,16,32,64,128,4096,8192,65536,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_6:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x20fe0]) s12_cfg (LevelN_nil true s12_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 2170205185142300190
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := fun _ h => by cases h
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,4,8,16]
def s13_QM : List Nat := [1,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 15 4 4 16 4369 65535 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,2,3,4]]
def s13_d_1:=[[w42,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2:=[[w101,w1,w2],[w15,w4,w2],[w4,w42,w2],[w1,w42,w2],[w42,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 2 [0]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 5 = s13_d_2.length := rfl
def s13_d_3:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 5) (nx := s13_x_2) (decHints s13_P 5 [0x10432]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 2011450875878972394
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s14_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,4,[2,3,1],false),(3689348814741910323,4,[0,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false),(18374966859414961920,3,[2,1,0],true)]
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
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[]),(2,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)]),(0,[(3,0,2)]),(2,[(3,0,1)])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,5,6,7,8,9,11,12],[0,2,4,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,32,64,128,256,512,2048,4096]
def s14_QM : List Nat := [1,4,16,1024,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 12 12 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,2,1,3,5,4,6,13,15,12,14,20,9,16,18,19],[21,7,8,11,17,22,23,37,38,46,10,24,25,26,27,28],[29,30,31,32,33,34,35,36,39,40,41,42,43,44,45]]
def s14_d_3:=[[w4,w93,w174,w0],[w218,w42,w2,w0],[w93,w340,w42,w0],[w42,w2,w175,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 1 [4]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 4 = s14_d_3.length := rfl
def s14_d_4:=[[w268,w4,w42,w2,w0],[w117,w161,w4,w1,w2],[w117,w15,w4,w2,w0],[w117,w29,w4,w1,w2],[w117,w4,w42,w2,w0],[w272,w4,w42,w0],[w161,w4,w1,w23,w2],[w15,w4,w23,w2,w0],[w202,w4,w1,w2,w0],[w63,w4,w1,w23,w0],[w29,w83,w4,w1,w0],[w29,w4,w1,w23,w2],[w29,w4,w1,w148,w0],[w288,w4,w1,w2,w0],[w83,w4,w1,w2,w0],[w83,w4,w1,w0],[w4,w218,w1,w2,w0],[w4,w142,w1,w2,w0],[w4,w219,w1,w2,w0],[w4,w315,w1,w2,w0],[w4,w318,w1,w2,w0],[w4,w1,w337,w2,w0],[w4,w1,w93,w2,w0],[w4,w1,w93,w0],[w4,w1,w174,w2,w0],[w4,w1,w23,w2,w98],[w4,w1,w23,w2,w248],[w4,w1,w345,w2,w0],[w4,w1,w233,w2,w0],[w4,w1,w233,w0],[w4,w1,w2,w175,w0],[w4,w93,w42,w2,w0],[w4,w93,w42,w0],[w4,w174,w42,w2,w0],[w4,w42,w23,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 4) (nx := s14_x_3) (decHints s14_P 63 [0x1b21fb4411e40731,0x2010167661060306,0x3017b4147b6b1404,0x16b4a0e4028151b1,0x40891914]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 35 = s14_d_4.length := rfl
def s14_d_5:=[[w117,w4,w1,w2,w0],[w199,w4,w1,w2,w0],[w161,w4,w1,w2,w0],[w15,w4,w2,w0],[w63,w4,w1,w2,w0],[w29,w4,w1,w2,w0],[w4,w1,w42,w2,w0],[w4,w1,w23,w2,w0],[w4,w1,w2,w0,w98],[w4,w1,w2,w0,w248],[w4,w42,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 35) (nx := s14_x_4) (decHints s14_P 226 [0xa2b0e352112054c0,0x1016c00e35758536,0x10e212219c1510e2,0x21228c13121017c0,0x5e202073b221212,0x2112038ba8b4b5e,0x35b0030e05c550b0,0xcab0e30c0b211205,0x21e08bb0052e03c2,0x1121212120e04202,0xeb151cc13311bcac,0x2bbcb5b30b00d04b,0x352e353bdb31b121,0x3dc5cb12125052e0,0x210e21c010210035,0x2231311fc1ec5db1,0xb412d1d4e0400200,0x42b4eb1913d19]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 11 = s14_d_5.length := rfl
def s14_d_6:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 11) (nx := s14_x_5) (decHints s14_P 26 [0xb02b030820ab3b0,0x934ba25b272329b0,3]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 9114861777597660798
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64]
def s15_QM : List Nat := [1,128]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 3 6 2 4 1365 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s15_d_2:=[[w6,w42,w2],[w303,w1,w2],[w305,w4,w2],[w82,w1,w149],[w211,w1,w2],[w4,w314,w1],[w4,w143,w239],[w4,w223,w2],[w4,w1,w338],[w4,w1,w236],[w4,w1,w347],[w4,w228,w2],[w4,w229,w2],[w313,w1,w2],[w219,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_2 : LevelN true s15_T 2 s15_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 1) rfl rfl (by decide +kernel)
def s15_x_2 := toC16 s15_d_2
theorem s15_n_2 : 15 = s15_d_2.length := rfl
def s15_d_3:=[[w74,w4,w1,w2],[w196,w4,w1,w2],[w101,w4,w1,w2],[w199,w4,w1,w2],[w15,w4,w1,w2],[w63,w4,w1,w2],[w6,w4,w1,w2],[w82,w4,w1,w2],[w4,w143,w1,w2],[w4,w1,w42,w2],[w4,w1,w2,w149],[w4,w1,w2,w239]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 15) (nx := s15_x_2) (decHints s15_P 18 [0x41b6a33b8952b70b,0x210210]) s15_cfg s15_l_2 s15_n_2 rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
theorem s15_n_3 : 12 = s15_d_3.length := rfl
def s15_d_4:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 12) (nx := s15_x_3) (decHints s15_P 12 [0x130b860a75492]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 2015954544226868218
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096]
def s16_QM : List Nat := [1,4,1024,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0]]
def s16_d_5:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [0xafe0]) s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 4485090715960753726
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := fun _ h => by cases h
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32]
def s17_QM : List Nat := [1,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3]]
def s17_d_1:=[[w1,w236],[w228,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_1 : LevelN true s17_T 1 s17_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 0) rfl rfl (by decide +kernel)
def s17_x_1 := toC16 s17_d_1
theorem s17_n_1 : 2 = s17_d_1.length := rfl
def s17_d_2:=[[w74,w1,w2],[w101,w1,w2],[w1,w42,w2],[w1,w2,w149]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 2) (nx := s17_x_1) (decHints s17_P 2 [1]) s17_cfg s17_l_1 s17_n_1 rfl (by decide +kernel)
def s17_x_2 := toC16 s17_d_2
theorem s17_n_2 : 4 = s17_d_2.length := rfl
def s17_d_3:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 4) (nx := s17_x_2) (decHints s17_P 4 [786]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 790393795055717112
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,16,32,64,128,512,2048]
def s18_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0]]
def s18_d_4:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0x5e0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 4538571777592016636
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) s19_B s15_B s15_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,512,1024,2048,4096,8192]
def s19_QM : List Nat := [1,2,256,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_5:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0xcfe0]) s19_cfg (LevelN_nil true s19_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 287671815721845758
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s20_B s13_B s13_L (by decide +kernel)
def s20_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,16,32,64,128,256,512]
def s20_QM : List Nat := [1,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [0x8e0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 274718254483635916
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (6148914691236517205,7,[1,2,3,4],false) := mkSlice (w := 0) s21_B s14_B s14_L (by decide +kernel)
def s21_Z : List SliceD := [(6148914691236517205,7,[1,2,3,4],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,1,4,5,8,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,64,128,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def s21_QM : List Nat := [1,2,16,32,256,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_7:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_7 : LevelN true s21_T 7 s21_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x20fe0]) s21_cfg (LevelN_nil true s21_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 8 := lowSearch s21_B s21_l_7 (by decide +kernel)

def s22_T : Nat := 2893606913523066920
def s22_R : List Nat := [0,1,2]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := fun _ h => by cases h
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32]
def s22_QM : List Nat := [1,2,4,16,64,128]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 63 2 6 64 65 4095 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3]]
def s22_d_1:=[[w74,w101],[w6,w82]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_1 : LevelN true s22_T 1 s22_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 0) rfl rfl (by decide +kernel)
def s22_x_1 := toC16 s22_d_1
theorem s22_n_1 : 2 = s22_d_1.length := rfl
def s22_d_2:=[[w74,w4,w1],[w101,w4,w2],[w6,w4,w2],[w82,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_2 : LevelN true s22_T 2 s22_d_2 := levelStep_fast (nl := 2) (nx := s22_x_1) (decHints s22_P 4 [0x1100]) s22_cfg s22_l_1 s22_n_1 rfl (by decide +kernel)
def s22_x_2 := toC16 s22_d_2
theorem s22_n_2 : 4 = s22_d_2.length := rfl
def s22_d_3:=[[w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 4) (nx := s22_x_2) (decHints s22_P 4 [786]) s22_cfg s22_l_2 s22_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 621506232009623712
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [32,128,2048]
def s23_QM : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 8191 3 13 8192 67117057 549755813887 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [0x7e0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 183144036973586568
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s24_B s14_B s14_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,7,11,13,15,17,19,23,25],[0,1,2,4,5,6,8,9,10,12,14,16,18,20,21,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,128,2048,8192,32768,131072,524288,8388608,33554432]
def s24_QM : List Nat := [1,2,4,16,32,64,256,512,1024,4096,16384,65536,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x20fe0]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 7992322441884626666
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,0,2)]),(2,[(0,0,2)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(3,3,1)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384]
def s25_QM : List Nat := [1,4,16,256,4096,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 14 14 63 10 6 64 18300341342965825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0,1,2,3,4,16,5,6,7,8,15,9,22,10,11,14],[18,26,17,23,12,13,19,20,21,24,25,27,28,29,30,31]]
def s25_d_3:=[[w63,w4,w323,w2],[w29,w4,w320,w0],[w4,w319,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 3 [0xab34]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 3 = s25_d_3.length := rfl
def s25_d_4:=[[w270,w4,w1,w2,w0],[w202,w4,w1,w2,w0],[w63,w82,w4,w1,w0],[w63,w4,w142,w1,w2],[w63,w4,w1,w23,w0],[w63,w4,w1,w2,w362],[w286,w4,w1,w2,w0],[w29,w83,w4,w1,w0],[w29,w11,w4,w1,w2],[w29,w4,w1,w23,w2],[w29,w4,w1,w148,w0],[w291,w4,w1,w2,w0],[w306,w4,w1,w2,w0],[w83,w4,w1,w2,w0],[w83,w4,w1,w0],[w4,w142,w1,w2],[w4,w142,w1,w2,w0],[w4,w1,w2,w175,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 3) (nx := s25_x_3) (decHints s25_P 31 [0xb340e140349b0152,0xe3b34a340030034,0x30e2b4]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 18 = s25_d_4.length := rfl
def s25_d_5:=[[w63,w4,w1,w2,w0],[w29,w4,w1,w2,w0],[w82,w4,w1,w2,w0],[w11,w4,w1,w2,w0],[w4,w1,w23,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 18) (nx := s25_x_4) (decHints s25_P 108 [0x7b0e1bba05822800,0x105b88080e052c3c,0xc0cdb0e0eba92291,0x18b10e90e11b11b1,0xe0fb116b05622600,0x6b72271140660650,0x110e71b1e11bcb00,0xb8b15b0a4b4c6b3,0x13e0110b00b20b2]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 5 = s25_d_5.length := rfl
def s25_d_6:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 5) (nx := s25_x_5) (decHints s25_P 24 [0x22a117b4b0051e2,0x105b22111e20]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 7 := lowSearch s25_B s25_l_6 (by decide +kernel)

def s26_T : Nat := 2013384942602484464
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,8,9),(1,24,26),(2,0,4),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,7,[2,3,0,4],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
def s26_Z : List SliceD := [(3689348814741910323,7,[2,3,0,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,6,7,9,11,12,13,14,15,20,21,22,23,24,25,27,28],[0,1,2,3,8,10,16,17,18,19,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,134217728,268435456]
def s26_QM : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,67108864,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_7:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x20fe0]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 3380566053639302890
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s27_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s27_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s27_B s4_B s4_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[0,1,3],false),(18374966859414961920,3,[0,1,2],false)]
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
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s27_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2,3,4]]
def s27_d_4:=[[w4,w1,w23,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 1 [2]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
theorem s27_n_4 : 1 = s27_d_4.length := rfl
def s27_d_5:=[[w4,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 1) (nx := s27_x_4) (decHints s27_P 8 [0x23249e19e0]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 774894838628809408
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,5,[1,3,2,4],false) := mkSlice (w := 1) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s28_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s28_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (281470681808895,4,[2,3,0,1],false) := mkSlice (w := 0) s28_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_4 : SliceProp true s28_R s28_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s28_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_5 : SliceProp true s28_R s28_T (12297641735351828480,4,[1,3,2],false) := mkSlice (w := 17) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_6 : SliceProp true s28_R s28_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s28_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_7 : SliceProp true s28_R s28_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s28_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_8 : SliceProp true s28_R s28_T (3674993371882992384,3,[0,2,4],false) := mkSlice (w := 8) s28_B s4_B s4_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,5,[1,3,2,4],false),(14757395258967641292,5,[0,2,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(281470681808895,4,[2,3,0,1],false),(9838263505978427528,4,[2,3,4],false),(12297641735351828480,4,[1,3,2],false),(14757170082422194176,4,[0,2,3],false),(5787213827046133840,3,[1,3,4],false),(3674993371882992384,3,[0,2,4],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_8
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(7,[]),(2,[]),(8,[]),(4,[]),(5,[]),(6,[]),(3,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[6,7,9,11,12,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,10,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [64,128,512,2048,4096,8192,16384,32768,4194304,8388608,33554432,134217728]
def s28_QM : List Nat := [1,2,4,8,16,32,256,1024,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 9 9 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[2,4,0,1,3,9,10,6,7,8,11,12,5,13,14,15]]
def s28_d_3:=[[w116,w197,w4,w2],[w194,w74,w1,w0],[w271,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
theorem s28_n_3 : 3 = s28_d_3.length := rfl
def s28_d_4:=[[w116,w74,w2,w0,w5],[w116,w4,w234,w2,w0],[w194,w4,w1,w2,w0],[w74,w1,w2,w240,w0],[w197,w4,w1,w2,w0],[w4,w344,w2,w0,w5],[w1,w2,w348,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 3) (nx := s28_x_3) (decHints s28_P 5 [0x5665a]) s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4 := toC16 s28_d_4
theorem s28_n_4 : 7 = s28_d_4.length := rfl
def s28_d_5:=[[w116,w4,w2,w0,w5],[w74,w1,w2,w0,w5],[w11,w1,w2,w0,w5],[w4,w143,w2,w0,w5],[w4,w1,w23,w2,w0,w5],[w4,w1,w234,w2,w0],[w4,w1,w2,w240,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 7) (nx := s28_x_4) (decHints s28_P 84 [0x861151b11333b0e1,0x51b1e04b0220011,0x1e01100221e070b0,0x10e00e13311e00e1,0x71e07491130021,0x1880e10b72b90468,0x44a90e]) s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
theorem s28_n_5 : 7 = s28_d_5.length := rfl
def s28_d_6:=[[w4,w1,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_6 : LevelN true s28_T 6 s28_d_6 := levelStep_fast (nl := 7) (nx := s28_x_5) (decHints s28_P 29 [0x5e30b35e2a2265e2,0x4403b40102b2e35,0x1e44b4]) s28_cfg s28_l_5 s28_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 7 := lowSearch s28_B s28_l_6 (by decide +kernel)

def stop_T : Nat := 8416230225116985480
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,4,12),(4,3,19),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (14757395258967641292,8,[2,5,4,3,0],false) := mkSlice (w := 2) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,8,[1,5,4,3,0],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[5,4,3,1,0],false) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,7,[2,5,4,1,3],false) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,7,[2,5,1,3,0],false) := mkSlice (w := 16) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (264913582878960,7,[3,1,0,5],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (868082074056920076,7,[5,4,3,0],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13889313184910721216,6,[5,4,3,0],false) := mkSlice (w := 6) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545447116,6,[2,0,5,3],false) := mkSlice (w := 2) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465148160,6,[2,1,0,5],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (4278255360,6,[2,1,0,4],false) := mkSlice (w := 8) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (11574427654092267680,6,[5,4,3,1],false) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (6148914691236517205,5,[1,3,2,5,4],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (281470681743360,5,[2,1,3,0],false) := mkSlice (w := 32) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (14699973487531969536,5,[2,4,5,0],false) := mkSlice (w := 10) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (12297641735351828480,5,[2,5,1,3],false) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (3435973836,5,[3,2,0,4],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (252645135,5,[1,3,0,4],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,1,3,0],false) := mkSlice (w := 48) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (211930866303168,5,[0,3,5],false) := mkSlice (w := 6) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (723401728380766730,4,[1,5,4,3],false) := mkSlice (w := 1) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (12249977906276641280,4,[2,4,5,1],false) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (6148820867675914240,4,[1,3,2,5],false) := mkSlice (w := 16) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (2863311530,4,[2,3,1,4],false) := mkSlice (w := 1) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121162240,4,[2,1,3],false) := mkSlice (w := 33) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (264913582817280,4,[1,3,0],false) := mkSlice (w := 36) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (864704322795998208,4,[4,5,0],false) := mkSlice (w := 10) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (176609055252640,4,[1,3,5],false) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (11574251045037015040,4,[5,3,1],false) := mkSlice (w := 21) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (13245679143948,4,[0,5,3],false) := mkSlice (w := 2) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (224300372118528,4,[2,0,5],false) := mkSlice (w := 10) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (16492674420480,4,[1,0,5],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (202116108,4,[3,0,4],false) := mkSlice (w := 2) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (3422604288,4,[2,0,4],false) := mkSlice (w := 10) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (251662080,4,[1,0,4],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (12297641732488560640,4,[2,1,3],false) := mkSlice (w := 49) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (17361376563513262080,4,[1,3,0],false) := mkSlice (w := 52) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (578721382704613384,3,[3,4,5],true) := mkSlice (w := 3) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (868068828377776128,3,[5,3,0],false) := mkSlice (w := 18) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (4278190080,3,[2,1,0],false) := mkSlice (w := 24) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (280375465082880,3,[2,1,0],false) := mkSlice (w := 40) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (9259542123273814144,3,[3,4,5],true) := mkSlice (w := 7) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (13889101254044418048,3,[5,3,0],false) := mkSlice (w := 22) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (186916976765440,3,[2,1,5],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (2694881440,3,[3,1,4],false) := mkSlice (w := 5) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (3233857728,3,[3,0,4],false) := mkSlice (w := 6) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (2852170240,3,[2,1,4],false) := mkSlice (w := 9) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (18374686479671623680,3,[2,1,0],false) := mkSlice (w := 56) stop_B s4_B s4_L (by decide +kernel)
def stop_Z : List SliceD := [(14757395258967641292,8,[2,5,4,3,0],false),(1085102592571150095,8,[1,5,4,3,0],false),(17361641481138401520,8,[5,4,3,1,0],false),(12297829382473034410,7,[2,5,4,1,3],false),(18446462603027742720,7,[2,5,1,3,0],false),(264913582878960,7,[3,1,0,5],false),(868082074056920076,7,[5,4,3,0],false),(13889313184910721216,6,[5,4,3,0],false),(225176545447116,6,[2,0,5,3],false),(280375465148160,6,[2,1,0,5],false),(4278255360,6,[2,1,0,4],false),(11574427654092267680,6,[5,4,3,1],false),(6148914691236517205,5,[1,3,2,5,4],false),(281470681743360,5,[2,1,3,0],false),(14699973487531969536,5,[2,4,5,0],false),(12297641735351828480,5,[2,5,1,3],false),(3435973836,5,[3,2,0,4],false),(252645135,5,[1,3,0,4],false),(18446462598732840960,5,[2,1,3,0],false),(211930866303168,5,[0,3,5],false),(723401728380766730,4,[1,5,4,3],false),(12249977906276641280,4,[2,4,5,1],false),(6148820867675914240,4,[1,3,2,5],false),(2863311530,4,[2,3,1,4],false),(187647121162240,4,[2,1,3],false),(264913582817280,4,[1,3,0],false),(864704322795998208,4,[4,5,0],false),(176609055252640,4,[1,3,5],false),(11574251045037015040,4,[5,3,1],false),(13245679143948,4,[0,5,3],false),(224300372118528,4,[2,0,5],false),(16492674420480,4,[1,0,5],false),(202116108,4,[3,0,4],false),(3422604288,4,[2,0,4],false),(251662080,4,[1,0,4],false),(12297641732488560640,4,[2,1,3],false),(17361376563513262080,4,[1,3,0],false),(578721382704613384,3,[3,4,5],true),(868068828377776128,3,[5,3,0],false),(4278190080,3,[2,1,0],false),(280375465082880,3,[2,1,0],false),(9259542123273814144,3,[3,4,5],true),(13889101254044418048,3,[5,3,0],false),(186916976765440,3,[2,1,5],false),(2694881440,3,[3,1,4],false),(3233857728,3,[3,0,4],false),(2852170240,3,[2,1,4],false),(18374686479671623680,3,[2,1,0],false)]
set_option maxHeartbeats 0 in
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
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(8,[]),(13,[]),(16,[]),(10,[]),(14,[]),(24,[]),(12,[]),(9,[]),(15,[]),(3,[]),(33,[]),(19,[]),(30,[]),(11,[]),(22,[]),(4,[]),(6,[]),(32,[]),(26,[]),(25,[]),(5,[]),(28,[]),(18,[]),(23,[]),(37,[]),(38,[]),(21,[]),(27,[]),(29,[]),(39,[]),(25,[(0,0,2)]),(26,[(1,0,1)]),(0,[(0,3,4)]),(45,[]),(6,[(0,2,3)]),(0,[(1,1,2)]),(46,[]),(6,[(1,0,1)]),(4,[(0,2,4)]),(19,[(1,1,2)]),(35,[]),(0,[(3,1,4)]),(44,[]),(34,[]),(41,[]),(31,[]),(43,[]),(33,[(1,0,1)]),(36,[]),(6,[(3,0,3)]),(0,[(2,3,4)]),(0,[(1,1,4)]),(6,[(1,1,0),(0,2,4)]),(3,[(0,1,3)]),(3,[(0,3,4)]),(32,[(2,0,1)]),(4,[(0,4,2),(3,5,3)]),(40,[]),(19,[(0,0,1)]),(33,[(1,0,2)]),(6,[(2,3,0),(3,4,2)]),(4,[(0,1,2)]),(4,[(0,3,4)]),(6,[(2,2,3)]),(19,[(0,1,2)]),(6,[(1,0,1),(2,2,3)]),(10,[(0,2,3)]),(6,[(3,0,2)]),(4,[(0,0,3)]),(6,[(1,1,0),(0,3,4)]),(19,[(3,0,1)]),(24,[(0,0,2)]),(8,[(0,1,2)]),(42,[]),(6,[(1,0,3)]),(4,[(0,2,3)]),(37,[(1,1,2)]),(0,[(1,2,1),(3,4,5)]),(6,[(3,3,2),(1,4,0),(1,1,0)]),(6,[(3,0,1)]),(6,[(3,1,3)]),(6,[(1,0,1),(1,0,2)]),(6,[(1,1,0),(3,3,4)]),(6,[(1,1,3)]),(6,[(1,0,2)]),(4,[(2,1,3)]),(8,[(2,1,2)]),(32,[(0,0,1)]),(6,[(1,3,1),(0,2,4)]),(6,[(3,0,3),(2,2,3)]),(4,[(2,1,3),(0,2,4)]),(6,[(3,0,1),(2,2,3)]),(46,[(0,1,2)]),(11,[(0,2,3)]),(19,[(0,0,2)]),(6,[(3,3,2),(1,4,0)]),(30,[(0,1,2)]),(6,[(2,3,1),(3,4,2)]),(6,[(3,1,3),(2,2,3)]),(6,[(1,0,3),(0,2,3)]),(4,[(0,4,2),(3,5,3),(3,3,1)]),(6,[(1,1,0),(0,2,4),(1,5,0)]),(33,[(0,1,2)]),(4,[(3,3,1),(3,5,2)]),(6,[(3,0,1),(0,2,3)]),(6,[(1,2,3)]),(8,[(1,1,2)]),(33,[(3,1,2)]),(34,[(0,0,2)]),(4,[(0,4,3),(3,5,2)]),(6,[(1,1,0),(0,3,4),(0,2,4)]),(9,[(0,1,3)]),(11,[(3,2,3)]),(24,[(1,0,1)]),(25,[(0,1,2)]),(6,[(2,3,1),(1,4,0)]),(47,[]),(11,[(3,0,3)]),(24,[(3,0,2)]),(6,[(0,3,2),(1,4,0)]),(6,[(1,0,1),(0,2,3)]),(6,[(1,3,1),(2,4,0)]),(6,[(1,1,0),(0,3,4),(3,5,2)]),(6,[(3,3,2),(1,1,0),(3,4,5)]),(5,[(3,0,3)]),(11,[(1,0,2)]),(15,[(0,2,3)]),(19,[(1,0,1)]),(24,[(0,1,2)]),(24,[(2,0,1)]),(28,[(3,0,2)]),(34,[(2,0,1)]),(38,[(1,0,1)]),(38,[(2,1,2)]),(2,[(3,2,0),(3,5,4)]),(5,[(0,0,2)]),(7,[(3,2,3)]),(8,[(3,1,2)]),(20,[(2,1,3)]),(43,[(0,1,2)]),(10,[(0,1,3),(1,4,0)]),(2,[(0,0,2)]),(10,[(0,1,3)]),(11,[(3,0,2)]),(32,[(1,1,2)]),(6,[(1,1,0),(3,4,2)]),(6,[(1,3,0),(0,2,4)]),(6,[(0,3,2),(1,4,0),(1,1,0)]),(6,[(1,2,0),(1,1,0),(0,3,5)]),(33,[(2,0,1)]),(6,[(1,1,3),(0,2,3)]),(6,[(2,2,3),(0,2,3)]),(6,[(0,3,2),(1,1,0),(3,4,5)]),(6,[(1,2,0),(1,1,0),(3,3,5)]),(6,[(3,0,1),(2,2,3),(0,2,3)]),(6,[(3,3,2),(1,1,0),(0,2,5)]),(15,[(3,2,3)]),(17,[(0,2,3)]),(17,[(3,2,3)]),(19,[(3,1,2)]),(28,[(1,0,1)]),(37,[(1,0,2)]),(37,[(3,0,2)]),(6,[(3,3,2),(1,4,1)]),(9,[(0,1,3),(0,2,4)]),(9,[(0,1,3),(2,2,4)]),(10,[(0,1,3),(0,2,4)]),(11,[(2,3,0),(3,4,2)]),(24,[(1,1,0),(0,3,2)]),(33,[(1,0,2),(0,1,2)]),(6,[(3,3,2),(2,3,1),(1,5,0)]),(10,[(0,1,3),(0,2,4),(1,4,0)]),(10,[(0,1,3),(2,2,4),(1,4,0)]),(1,[(0,1,3)]),(1,[(3,3,4)]),(6,[(3,1,2)]),(9,[(2,1,2)]),(10,[(2,1,2)]),(10,[(3,2,3)]),(1,[(0,3,1),(1,5,2)]),(1,[(0,4,3),(2,5,1)]),(1,[(1,3,1),(0,4,5)]),(1,[(3,1,4),(0,3,4)]),(4,[(2,1,3),(0,2,3)]),(10,[(0,1,3),(0,2,3)]),(10,[(0,1,3),(2,2,4)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[7,13,14,15,26,30,38,39,42,54,55,60,61,62],[5,6,10,22,23,24,31,40,47,52,57,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [128,8192,16384,32768,67108864,1073741824,274877906944,549755813888,4398046511104,18014398509481984,36028797018963968,1152921504606846976,2305843009213693952,4611686018427387904]
def stop_QM : List Nat := [32,64,1024,4194304,8388608,16777216,2147483648,1099511627776,140737488355328,4503599627370496,144115188075855872,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 186 186 4095 14 12 4096 (ofL [281543712968705,281543712968705,68736258049]) (ofL [1152921504606846975,1152921504606846975,281474976710655]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[5,2,0,1,3,10,4,11,17,6,12,7,13,18,8,16],[19,14,21,24,25,9,30,31,29,23,32,34,36,15,22,37],[20,26,35,38,52,33,69,41,27,66,47,58,60,43,49,40],[55,50,44,51,65,42,53,54,56,63,59,61,62,64,57,48],[71,77,46,82,87,74,79,80,68,78,81,67,75,83,92,70],[73,84,88,89,91,85,86,259,187,194,198,233,90,101,266,76],[95,192,196,214,189,190,193,199,210,216,222,227,232,236,296,191],[197,204,205,208,213,215,223,228,229,230,234,237,238,250,258,271],[274,72,93,96,97,98,99,104,110,113,120,188,195,207,209,220],[224,226,239,241,242,251,261,262,265,272,273,287,298,324,28,100],[103,122,186,200,201,202,203,206,211,212,219,225,231,240,243,244],[246,248,249,267,268,270,275,278,283,286,299,300,301,302,365,367],[381,383,102,105,217,235,245,252,255,260,263,269,280,281,284,288],[294,297,307,308,310,317,318,319,328,332,333,339,340,347,350,351],[378,386,404,407,433,455,39,45,106,107,109,115,221,247,253,254],[256,257,264,276,277,282,285,293,295,312,313,314,315,316,320,322],[325,326,327,330,331,335,345,346,359,371,372]]
def stop_d_3:=[[w12,w140,w6,w7],[w12,w68,w9,w7],[w12,w6,w7,w85],[w12,w4,w7,w85],[w62,w140,w6,w7],[w62,w6,w7,w85],[w62,w4,w7,w85],[w118,w9,w6,w7],[w119,w4,w1,w13],[w275,w4,w1,w13],[w9,w6,w7,w60],[w9,w6,w7,w84],[w9,w52,w78,w2],[w9,w171,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 4 [0x2a0dfcbcb8b]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 14 = stop_d_3.length := rfl
def stop_d_4:=[[w253,w57,w4,w7,w13],[w154,w9,w7,w2,w0],[w154,w16,w7,w2,w0],[w10,w138,w4,w7,w13],[w10,w19,w4,w7,w13],[w10,w141,w4,w7,w13],[w10,w11,w4,w7,w13],[w191,w6,w7,w13,w3],[w191,w4,w7,w13,w3],[w261,w57,w4,w7,w13],[w57,w12,w4,w7,w13],[w57,w62,w4,w7,w13],[w57,w32,w4,w13,w3],[w57,w19,w4,w13,w3],[w57,w4,w128,w13,w3],[w57,w4,w7,w13,w87],[w57,w4,w7,w13,w18],[w265,w4,w127,w238,w3],[w12,w51,w9,w6,w7],[w12,w32,w4,w1,w13],[w12,w120,w6,w7,w0],[w12,w68,w6,w7,w0],[w12,w9,w6,w7,w14],[w12,w9,w6,w7,w27],[w12,w9,w7,w78,w2],[w12,w58,w6,w7,w2],[w12,w19,w4,w1,w13],[w12,w6,w4,w7,w13],[w12,w6,w7,w13],[w12,w6,w7,w13,w8],[w138,w19,w1,w13,w3],[w138,w6,w7,w13,w3],[w62,w32,w4,w1,w13],[w62,w19,w4,w1,w13],[w62,w6,w4,w7,w13],[w62,w6,w7,w13],[w62,w6,w7,w13,w8],[w73,w6,w20,w18,w8],[w118,w9,w6,w1,w8],[w118,w9,w4,w1,w8],[w32,w141,w1,w13,w3],[w32,w11,w1,w13,w3],[w32,w4,w1,w13,w87],[w32,w4,w1,w84,w0],[w32,w4,w1,w131,w0],[w119,w6,w7,w2,w0],[w119,w4,w1,w27,w0],[w120,w6,w31,w0,w3],[w120,w6,w7,w0,w18],[w276,w6,w7,w0,w3],[w90,w6,w52,w2,w0],[w201,w9,w6,w2,w8],[w26,w4,w7,w13,w3],[w285,w4,w7,w13,w3],[w140,w6,w7,w13,w3],[w140,w6,w7,w0,w3],[w68,w9,w7,w0,w3],[w68,w16,w7,w0,w3],[w68,w6,w7,w0,w18],[w68,w11,w7,w0,w3],[w167,w6,w7,w0,w3],[w293,w6,w7,w0,w3],[w9,w122,w6,w7,w2],[w9,w6,w52,w7,w2],[w9,w6,w7,w2,w50],[w9,w6,w7,w20,w3],[w9,w6,w7,w13,w3],[w9,w6,w1,w60,w8],[w9,w4,w1,w60,w8],[w58,w4,w43,w7,w2],[w46,w6,w7,w13,w3],[w296,w6,w7,w13,w3],[w16,w6,w7,w13,w3],[w19,w6,w7,w13,w3],[w19,w4,w1,w13,w87],[w19,w4,w1,w84,w0],[w19,w4,w1,w131,w0],[w6,w304,w7,w0,w3],[w6,w141,w7,w13,w3],[w6,w11,w7,w13,w3],[w6,w4,w45,w20,w8],[w6,w4,w7,w20,w18],[w6,w4,w7,w60,w0],[w6,w4,w7,w108,w0],[w6,w4,w7,w13,w87],[w6,w4,w7,w13,w18],[w6,w4,w7,w84,w0],[w6,w4,w7,w131,w0],[w6,w31,w7,w20,w3],[w6,w52,w78,w2,w0],[w6,w171,w7,w2,w0],[w6,w334,w7,w2,w0],[w6,w45,w20,w8],[w6,w7,w336,w0,w3],[w6,w7,w230,w2,w0],[w6,w7,w232,w2,w0],[w6,w7,w20,w22,w3],[w6,w7,w20,w0,w186],[w6,w7,w20,w18],[w6,w7,w60,w0],[w6,w7,w60,w0,w8],[w6,w7,w108,w0],[w6,w7,w13,w85,w3],[w6,w7,w13,w0,w87],[w6,w7,w13,w87],[w6,w7,w13,w18],[w6,w7,w84,w0],[w6,w7,w84,w0,w8],[w6,w7,w85,w0,w3],[w6,w7,w131,w0],[w308,w4,w7,w13,w3],[w4,w171,w7,w2,w0],[w4,w43,w7,w13],[w4,w43,w7,w13,w8],[w4,w7,w13,w351],[w4,w7,w13,w85,w3],[w4,w7,w85,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 14) (nx := stop_x_3) (decHints stop_P 164 [0xe5baccb42f5cbcb,0xfe1fcbb2f1e5bbaf,0xcb72fd1f76f20f20,0xfc2ff1fd1f76f53f,0xb92f66fcb2a0df42,0x76f05fbbbb20f0ec,0xf0ecb62f15f20fcb,0xfcba2f43fbbbb20,0xb31f877e1fb2fac2,0xcbb7b9b5b5bcbcb8,0xbd1fbb9b76f8a2fa,0x46f0ecbf1f0ecb58,0xcbb72facbb7bbbcb,0xacbb7e50dfacbb7a,0x8bf1f77cbcbacbb7,0x1a0df8090df8c2f8,0x480df77accb480df,0x72fcb88bbac77bb7,0xbcb77cbbb43fbbac,0x53fcbacacbbac77b,0x6f5bbbbb05f7bbac,0xdf8a0df5b5bcbcb5,0xf62f75b5bcbcb8a0,146]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 117 = stop_d_4.length := by decide +kernel
def stop_d_5:=[[w41,w4,w52,w7,w2,w0],[w254,w4,w31,w7,w2,w0],[w28,w26,w44,w2,w0,w5],[w28,w9,w1,w147,w5,w3],[w28,w9,w1,w20,w5,w3],[w17,w9,w1,w20,w5,w3],[w154,w6,w7,w2,w0],[w10,w21,w19,w4,w7,w0],[w10,w32,w11,w7,w2,w0],[w10,w198,w4,w7,w2,w0],[w10,w163,w4,w7,w2,w0],[w10,w58,w4,w7,w2,w0],[w10,w207,w4,w7,w2,w0],[w10,w19,w4,w7,w237,w0],[w10,w19,w4,w7,w27,w0],[w10,w103,w4,w7,w2,w0],[w10,w103,w7,w2,w0],[w10,w11,w4,w7,w27,w0],[w10,w4,w31,w7,w130,w0],[w10,w4,w31,w7,w27,w0],[w10,w4,w7,w146,w0],[w10,w4,w7,w105,w2,w0],[w10,w4,w7,w13],[w10,w4,w7,w13,w0],[w155,w6,w7,w2,w0],[w155,w11,w7,w1,w2,w0],[w55,w73,w6,w20,w5,w3],[w24,w26,w9,w6,w2,w3],[w137,w48,w4,w1,w2,w0],[w137,w4,w52,w7,w2,w0],[w137,w4,w7,w2,w0],[w57,w4,w7,w13,w0,w3],[w57,w4,w7,w13,w3],[w57,w4,w7,w13,w3,w8],[w89,w4,w7,w130,w0,w3],[w89,w4,w7,w27,w0,w3],[w12,w51,w9,w6,w1,w8],[w12,w51,w9,w4,w1,w8],[w12,w32,w6,w7,w2,w0],[w12,w32,w4,w1,w27,w0],[w12,w90,w6,w7,w2,w0],[w12,w15,w9,w6,w2,w8],[w12,w48,w6,w7,w2,w0],[w12,w9,w6,w4,w7,w2],[w12,w9,w6,w7,w2],[w12,w9,w6,w7,w2,w8],[w12,w9,w6,w1,w14,w8],[w12,w9,w4,w1,w14,w8],[w12,w58,w6,w1,w2,w8],[w12,w58,w4,w7,w1,w2],[w12,w58,w4,w1,w2,w8],[w12,w46,w6,w7,w2,w0],[w12,w19,w6,w7,w2,w0],[w12,w19,w4,w1,w27,w0],[w12,w6,w40,w7,w2,w0],[w12,w6,w4,w7,w14,w0],[w12,w6,w4,w7,w27,w0],[w12,w6,w7,w78,w2,w0],[w12,w6,w7,w94,w2,w0],[w12,w6,w7,w14,w0],[w12,w6,w7,w14,w0,w8],[w12,w6,w7,w27,w0],[w12,w6,w7,w27,w0,w8],[w12,w123,w4,w7,w2,w0],[w12,w4,w7,w1,w13],[w12,w4,w7,w1,w13,w8],[w138,w4,w7,w1,w13,w3],[w62,w4,w7,w1,w13],[w62,w4,w7,w1,w13,w8],[w73,w9,w6,w20,w5,w3],[w73,w9,w4,w20,w5,w3],[w73,w6,w20,w0,w3,w8],[w73,w6,w20,w56,w5,w3],[w73,w6,w20,w5,w3,w18],[w51,w9,w75,w1,w5,w3],[w51,w9,w6,w7,w0,w3],[w51,w9,w59,w1,w5,w3],[w118,w9,w6,w1,w5,w3],[w118,w9,w4,w1,w5,w3],[w21,w46,w6,w7,w0,w3],[w21,w19,w6,w7,w0,w3],[w32,w26,w7,w2,w0,w3],[w32,w6,w7,w2,w0,w18],[w32,w69,w7,w2,w0,w3],[w32,w11,w1,w27,w0,w3],[w32,w4,w43,w7,w2,w0],[w32,w4,w1,w13,w0,w3],[w32,w4,w1,w13,w3],[w32,w4,w1,w27,w0,w18],[w119,w4,w7,w1,w2,w0],[w119,w4,w1,w2,w0,w8],[w120,w6,w4,w7,w0,w3],[w120,w6,w7,w0,w3],[w282,w4,w1,w2,w22,w8],[w90,w4,w52,w1,w2,w0],[w90,w4,w43,w7,w2,w0],[w201,w9,w6,w2,w5,w3],[w163,w6,w7,w2,w0,w3],[w26,w4,w7,w27,w0,w3],[w164,w4,w7,w2,w0,w3],[w48,w6,w1,w2,w0,w50],[w48,w4,w52,w1,w2,w0],[w48,w4,w43,w7,w2,w0],[w292,w6,w7,w2,w0,w3],[w68,w6,w4,w7,w0,w3],[w68,w6,w7,w0,w3],[w68,w6,w7,w0,w3,w8],[w68,w4,w7,w0,w3],[w167,w19,w4,w1,w0,w3],[w167,w4,w7,w1,w0,w3],[w168,w6,w7,w2,w0,w3],[w9,w122,w6,w1,w2,w8],[w9,w122,w4,w1,w2,w8],[w9,w6,w31,w7,w2,w3],[w9,w6,w92,w2,w30,w5],[w9,w6,w92,w2,w0,w8],[w9,w6,w7,w2,w22,w3],[w9,w6,w7,w2,w0,w67],[w9,w6,w7,w14,w0,w3],[w9,w6,w7,w27,w0,w3],[w9,w6,w1,w2,w50,w8],[w9,w6,w1,w20,w3,w8],[w9,w6,w1,w60,w5,w3],[w9,w4,w1,w2,w50,w8],[w9,w4,w1,w20,w3,w8],[w9,w4,w1,w60,w5,w3],[w9,w7,w78,w2,w0,w3],[w9,w1,w2,w30,w5,w135],[w9,w1,w2,w30,w5,w66],[w58,w6,w7,w2,w0,w3],[w46,w6,w45,w2,w0,w8],[w46,w6,w7,w2,w0,w18],[w46,w6,w7,w27,w0,w3],[w46,w6,w1,w2,w0,w50],[w46,w4,w1,w2,w0,w50],[w16,w6,w7,w27,w0,w3],[w16,w7,w78,w2,w0,w3],[w19,w6,w45,w2,w0,w8],[w19,w6,w7,w2,w0,w18],[w19,w6,w7,w27,w0,w3],[w19,w4,w43,w7,w2,w0],[w19,w4,w7,w1,w13,w3],[w19,w4,w1,w13,w0,w3],[w19,w4,w1,w13,w3],[w19,w4,w1,w27,w0,w18],[w19,w44,w7,w2,w0,w3],[w19,w1,w2,w0,w180,w3],[w6,w210,w7,w2,w0,w3],[w6,w125,w7,w2,w0,w3],[w6,w54,w4,w7,w0,w3],[w6,w54,w36,w0,w5,w3],[w6,w54,w7,w0,w3],[w6,w54,w7,w0,w3,w8],[w6,w54,w1,w34,w5,w3],[w6,w11,w7,w27,w0,w3],[w6,w4,w52,w7,w2,w0],[w6,w4,w45,w20,w5,w3],[w6,w4,w45,w14,w0,w8],[w6,w4,w7,w146,w0,w3],[w6,w4,w7,w2,w0,w50],[w6,w4,w7,w20,w0,w3],[w6,w4,w7,w14,w0,w18],[w6,w4,w7,w13,w0,w3],[w6,w4,w7,w13,w3],[w6,w4,w7,w27,w0,w18],[w6,w4,w1,w20,w18,w8],[w6,w4,w1,w60,w0,w8],[w6,w4,w1,w108,w0,w8],[w6,w220,w7,w2,w0,w3],[w6,w222,w7,w2,w0,w3],[w6,w31,w7,w2,w0,w184],[w6,w31,w7,w14,w0,w3],[w6,w31,w7,w130,w0,w3],[w6,w31,w7,w27,w0,w3],[w6,w322,w7,w2,w0,w3],[w6,w52,w7,w2,w0],[w6,w52,w7,w2,w0,w8],[w6,w324,w7,w2,w0,w3],[w6,w332,w20,w0,w5,w3],[w6,w92,w2,w0,w8],[w6,w36,w147,w0,w5,w3],[w6,w36,w20,w0,w5,w3],[w6,w227,w2,w22,w0,w8],[w6,w45,w20,w5,w3],[w6,w45,w14,w0,w8],[w6,w7,w78,w2,w0,w18],[w6,w7,w146,w0,w3],[w6,w7,w105,w2,w0,w3],[w6,w7,w231,w2,w0,w3],[w6,w7,w2,w34,w3],[w6,w7,w2,w22,w0,w114],[w6,w7,w2,w0,w50],[w6,w7,w2,w0,w180,w3],[w6,w7,w2,w0,w151],[w6,w7,w2,w0,w86],[w6,w7,w2,w0,w67],[w6,w7,w2,w0,w113],[w6,w7,w2,w0,w61],[w6,w7,w20,w0,w3],[w6,w7,w20,w0,w3,w8],[w6,w7,w14,w22,w0,w3],[w6,w7,w14,w0,w18],[w6,w7,w13,w0,w3],[w6,w7,w13,w0,w3,w8],[w6,w7,w13,w3],[w6,w7,w13,w3,w8],[w6,w7,w27,w22,w0,w3],[w6,w7,w27,w0,w18],[w6,w1,w147,w34,w5,w3],[w6,w1,w20,w47,w5,w3],[w6,w1,w20,w34,w5,w3],[w6,w1,w20,w22,w3,w8],[w6,w1,w20,w0,w186,w8],[w6,w1,w20,w18,w8],[w6,w1,w60,w0,w8],[w6,w1,w108,w0,w8],[w123,w4,w1,w2,w0,w50],[w54,w4,w1,w34,w5,w3],[w141,w4,w7,w1,w13,w3],[w11,w4,w7,w1,w13,w3],[w11,w7,w1,w2,w0,w151],[w40,w4,w43,w7,w2,w0],[w4,w31,w1,w2,w0,w151],[w4,w52,w1,w94,w2,w0],[w4,w43,w7,w94,w2,w0],[w4,w43,w7,w27,w0],[w4,w43,w7,w27,w0,w8],[w4,w127,w1,w238,w3],[w4,w128,w1,w13,w3],[w4,w7,w1,w105,w2,w18],[w4,w7,w1,w230,w2,w0],[w4,w7,w1,w232,w2,w0],[w4,w7,w1,w13,w0,w87],[w4,w7,w1,w13,w87],[w4,w7,w1,w13,w18],[w4,w7,w1,w84,w0],[w4,w7,w1,w84,w0,w8],[w4,w7,w1,w131,w0],[w222,w7,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 117) (nx := stop_x_4) (decHints stop_P 1354 [0xb8b22fcb36f71881,0xe05880e0222b2b8,0x9bd1f05f9b9bbb9b,0x890df87557cbbb2e,0x2166f789b4a0df31,0xf9b9b87a2f80f887,0x2e9b89b51f884f84,0xccb87cb62f5b851f,0xf9b5bcb9ccbcb789,0xdf31889bcb77280d,0x5b5b1e71e5b9b5a0,0xdf9b9ba2f0e5b08f,0xdf92f280df43f280,0xe5bcb9bfd9b9c280,0xdffdfd62f1e5bcb0,0x2779bfd9b9c88280,0xb7b9b7b7b0580e02,0xf31f07b7b9b7b9b7,0xf88221e820fa90d,0x72fa6f5b770e5882,0xb15f775b5b33fe1f,0x9bf1fc2f5b5b76f5,0x771e5b53f96f779b,0x7f63fcb55f9c79c,0xf73fd3f13f9b117f,0xda80df31f8ac9b23,0x67f5cb59ddb9bcb9,0xb559dcb0e577f0e5,0x3fcb46fd2f863f8c,0xf24f9dcb35f0ecb8,0xfcb3bf46f46fcb46,0x6fd8fd6f66f4bf83,0xac9beaf9b66fd6f6,0xa80dfb5f84fd6f58,0x5fcb97f0db39be6f,0xf9b8bf1b7f93fcbe,0x9b29f18ac090dfd2,0xb8bbfac0e820f0e8,0xbacc6fac83fcb88b,0x820f0e820fe7f0ec,0xacacbb8421dfac0e,0xcbac8835fcbac25f,0x3f20fcbf8cbcb82f,0xf1ecb20f2ecb19ba,0xb93f73fe6f5b5b16,0x2fcb5b5bcbcb82fc,0xba3f20ff7f20fcb7,0xcb92f98fe2f7e1f5,0x5b5b16f1ecb20f2e,0x1bfcb45fad0dff6f,0xfcb53fcb5b5bcbcb,0xb5b5bf2f20ff7f20,0xfcb82bb3fac7b3f8,0xb07f55f63facbba5,0xfb1f19f05b80df7c,0x3f580df7b09b480d,0x9b73fca0df7b03f0,0x9b9b5b5b9b5b5b7b,0x9b9bf1f9b7b65f7b,0x17fdbe3fad0dfc3f,0xdf9b77887b5b813f,0x779b02f7b9b77711,0xac8b23f89bc6ff3f,0x87504f2b2b2a0df8,0xdb0214f5b890df21,0x8f85f8877e90df8b,0x7bbbb95f37f7b9bf,0x881e77b7b25f47f7,0xb9bbb7b7bb8f9b7b,0x42f1280f8b57f9b7,0xcb567fcbcb04fcb5,0xdf55db90df9b0cb,0xb42fe0fbbe0f5db9,0xf1bbe0f5b90df09,0x5fcb8bb785cb42fe,0xf8bb785f7b9b83fa,0x24f46fcb35fc8f95,0x4bf5b46f3bfa5fbb,0xd2f42fd1fcb8b00,0xf990dfd6f66f1078,0xbf7eaf05bf9b990d,0xb8b31f34f37f8bb2,0xb490df64f8bb05fc,0xc57f9b490df64f8b,0xf9b7bd8f58acc1fb,0xf9a0dfa2fe50dfc1,0xf770e7b9be6fba0d,0xfbb7be2f7b7be50d,0x50dfe50dfc2fe50d,0xbc5f180dff6fe8fe,0xdf7b21870042f07,0xe7b70df2187dd5b7,0xbcb77887b9bcbcb0,0x5f8bbb8f77a0df7c,0x2f1b1b8823f556fd,0x805837b5b5b32f83,0xf09f87f87f7b7bfc,0xf7bfd7bd5ffdfd28,0x1f18f5b5b7793f44,0xbf7b9b7bc1f5b5be,0x7bbb7bac7b98f7b7,0xdff5f44f45fa7f77,0xad4bfcb87f32f0a0,0xb10789b09fe4f97f,0xcb136f78b7851f08,0x854f02f87a8f722f,0x79ccb87cb9ccbcb7,0xf823fb7f9b8b108,0xe820f81177f5882,0x80e58550e820f822,0xe0fbbbb42f8b8781,0x522f55e0f5bb22bb,0xbbbb2b2bac2b1b1b,0xfcbbb7788bbbbc7f,0xbf8bb1a0dfbbbbc7,0xb9b7b9b9b480df09,0xbcb7788779bcb777,0xbbb0e6b9b109b10c,0xf5005bb85d8055db,0x4f58820f8012f122,0xf22880e5811820f2,0xe9b220e9b0e6b42,0xb7be0f7b7b5008bb,0x855e0f57b22e0f7,0xfbbbbe0fbbbb110e,0x80855e0f5bb22e0,0xdfbbbb0e6b0110e,0xe6b11080e5bb2239,0xe5bb22390dfbbbb0,0x9b9ba5ffc8811080,0xbcbfcd7f1e7fc54f,0xcabfbb9bcbbb39fb,0x77f3fbb0e87abf7f,0xbb06f1ebb39fcbbb,0xdfd34f85f59f88bb,0xe79bfd9b9c88c8ff,0xdfbbcbaccb121df1,0x7fd882faccbbb321,0x1f7fd7b7b9ca3fbb,0xb2f49f6bf7b7b9bc,0xd9b9cacbbbbac27f,0xb221dfbbac3e79bf,0xb7bc1f7b7b1bfacb,0xf2fbb4e7fd9b5bf7,0xb879c1e7fd7b7b9c,0xcbbb7788bb47fbbb,0xb36fdbf1ebb321df,0xfbbd7fbaf7abf88b,0xfbbcbb3fcbcb0a0d,0xbbb39fbbcbbbbbc7,0xbfcb0e8ad77bbacb,0xbac88bbfe7f8ac83,0xebb06fbbcbcbe4fb,0xfac5b75f77a0df01,0xac5b14f743f7bf65,0xdbb80df62fd5f03f,0xf156f56f8b9bdb51,0x885b880eac88090d,0xbf7f8cbcb16fcbac,0xb6f9b770e7b9b7b7,0xb9b7b7bac40f9b9b,0xf9b9b86f9b770e7,0x9f480df319f9bcb4,0x6f121df69fa80df2,0xfcb5b5bc80dfbaf3,0x221dfbafa7fc3fe8,0xfbaf775b5bbafbaf,0x44f5bcb1e5bbaf96,0x75b5bcbcb321dfcb,0x5bac1e5bcba6fcb7,0x8421df8e5fd3fb5f,0xcb88ac0e85bacac8,0xe3fc5f5b8cbf5bac,0xb36f36fdbf36ff5f,0x889b5b5bcb36f1e5,0x9b8b8b9b9b8b851f,0x31f31f9b9b51f4e]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 239 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w41,w10,w4,w31,w7,w2,w0],[w41,w4,w45,w2,w0],[w41,w4,w7,w2,w0,w179],[w41,w4,w1,w2,w0,w359],[w28,w51,w9,w1,w0,w5,w3],[w28,w9,w36,w2,w0,w5,w3],[w28,w9,w1,w2,w34,w5,w3],[w28,w9,w1,w106,w0,w5,w3],[w28,w9,w1,w14,w0,w5,w3],[w28,w6,w54,w1,w0,w5,w3],[w28,w6,w7,w2,w0,w3],[w28,w6,w1,w147,w0,w5,w3],[w28,w6,w1,w20,w0,w5,w3],[w28,w54,w4,w1,w0,w5,w3],[w28,w11,w44,w1,w2,w0,w5],[w28,w4,w33,w44,w2,w0,w5],[w17,w51,w9,w1,w0,w5,w3],[w17,w9,w1,w2,w47,w5,w3],[w17,w9,w1,w14,w0,w5,w3],[w17,w19,w7,w1,w2,w0,w3],[w17,w6,w54,w1,w0,w5,w3],[w17,w6,w7,w2,w0,w3],[w17,w6,w1,w20,w0,w5,w3],[w17,w11,w129,w1,w2,w0,w5],[w10,w21,w4,w7,w0],[w10,w32,w4,w7,w2,w0],[w10,w80,w4,w7,w2,w0],[w10,w19,w4,w7,w2,w0],[w10,w11,w4,w77,w2,w0],[w10,w11,w4,w7,w2,w0],[w10,w11,w36,w2,w0,w5],[w10,w11,w44,w2,w0,w5],[w10,w4,w126,w44,w2,w0,w5],[w10,w4,w31,w7,w2,w0],[w10,w4,w31,w7,w2,w0,w5],[w10,w4,w31,w7,w2,w0,w8],[w10,w4,w7,w2,w22,w0],[w10,w4,w7,w2,w178,w0],[w10,w4,w7,w27,w0],[w155,w4,w7,w1,w2,w0],[w257,w6,w1,w20,w0,w5,w3],[w55,w6,w4,w1,w20,w5,w3],[w55,w6,w1,w20,w5,w3],[w24,w15,w9,w6,w2,w0,w3],[w24,w15,w16,w6,w2,w0,w3],[w24,w26,w16,w6,w2,w0,w3],[w24,w26,w6,w2,w0,w3],[w24,w9,w16,w6,w1,w2,w3],[w24,w9,w16,w4,w1,w2,w3],[w24,w9,w6,w11,w1,w2,w3],[w24,w9,w11,w4,w1,w2,w3],[w24,w6,w36,w2,w0,w3],[w24,w6,w1,w2,w34,w3],[w156,w9,w1,w2,w0,w5,w3],[w156,w16,w1,w2,w0,w5,w3],[w79,w9,w1,w2,w0,w5,w3],[w79,w16,w1,w2,w0,w5,w3],[w71,w9,w1,w2,w30,w5,w3],[w35,w9,w1,w2,w30,w5,w3],[w157,w6,w1,w14,w0,w3],[w159,w4,w7,w1,w2,w0,w3],[w137,w4,w1,w2,w0,w8],[w89,w40,w4,w1,w2,w0,w3],[w89,w4,w31,w7,w2,w0,w3],[w89,w4,w7,w2,w0,w3],[w269,w6,w1,w2,w0,w5,w3],[w195,w6,w1,w2,w0,w5,w3],[w12,w51,w9,w6,w1,w5,w3],[w12,w51,w9,w4,w1,w5,w3],[w12,w32,w4,w7,w1,w2,w0],[w12,w32,w4,w1,w2,w0,w8],[w12,w90,w4,w7,w1,w2,w0],[w12,w15,w9,w6,w2,w5,w3],[w12,w15,w6,w2,w0,w8],[w12,w48,w6,w1,w2,w0,w8],[w12,w48,w4,w7,w1,w2,w0],[w12,w9,w6,w4,w1,w2,w8],[w12,w9,w6,w1,w2,w8],[w12,w9,w6,w1,w14,w5,w3],[w12,w9,w4,w1,w2,w8],[w12,w9,w4,w1,w14,w5,w3],[w12,w46,w6,w1,w2,w0,w8],[w12,w46,w4,w1,w2,w0,w8],[w12,w19,w6,w1,w2,w0,w8],[w12,w19,w4,w7,w1,w2,w0],[w12,w19,w4,w1,w2,w0,w8],[w12,w6,w40,w1,w2,w0,w8],[w12,w6,w4,w7,w2,w0],[w12,w6,w4,w7,w2,w0,w8],[w12,w6,w4,w1,w14,w0,w8],[w12,w6,w7,w2,w0],[w12,w6,w7,w2,w0,w8],[w12,w6,w1,w14,w0,w8],[w12,w123,w4,w1,w2,w0,w8],[w12,w40,w4,w7,w1,w2,w0],[w12,w4,w7,w1,w94,w2,w0],[w12,w4,w7,w1,w27,w0],[w12,w4,w7,w1,w27,w0,w8],[w73,w6,w4,w20,w0,w5,w3],[w73,w6,w20,w0,w5,w3],[w51,w9,w6,w1,w30,w5,w3],[w51,w9,w6,w1,w0,w3,w8],[w51,w9,w4,w1,w30,w5,w3],[w51,w9,w4,w1,w0,w3,w8],[w160,w6,w4,w1,w34,w5,w3],[w160,w6,w1,w34,w0,w5,w3],[w160,w6,w1,w34,w5,w3],[w21,w26,w16,w6,w0,w5,w3],[w21,w26,w6,w0,w5,w3],[w21,w46,w6,w1,w0,w3,w8],[w21,w19,w6,w1,w0,w3,w8],[w21,w19,w4,w7,w1,w0,w3],[w21,w6,w4,w7,w0,w3],[w21,w6,w4,w1,w34,w5,w3],[w21,w6,w36,w0,w5,w3],[w21,w6,w7,w0,w3],[w21,w6,w7,w0,w3,w8],[w21,w6,w1,w34,w5,w3],[w32,w29,w7,w1,w2,w0,w3],[w32,w6,w7,w2,w0,w3],[w32,w11,w7,w1,w2,w0,w3],[w32,w4,w31,w1,w2,w0,w3],[w32,w4,w7,w1,w2,w0,w18],[w32,w4,w1,w2,w22,w0,w3],[w32,w4,w1,w27,w0,w3],[w198,w4,w7,w1,w2,w0,w3],[w80,w19,w4,w1,w2,w0,w3],[w80,w6,w4,w7,w2,w0,w3],[w80,w6,w7,w2,w0,w3],[w80,w40,w4,w1,w2,w0,w3],[w90,w6,w7,w2,w0,w3],[w15,w9,w6,w2,w30,w5,w3],[w15,w9,w6,w2,w0,w3,w8],[w15,w16,w2,w56,w5,w3],[w15,w4,w43,w2,w0,w8],[w15,w1,w2,w0,w50,w8],[w162,w6,w14,w0,w5,w3],[w121,w75,w2,w0,w5,w3],[w121,w6,w2,w0,w5,w3],[w163,w4,w7,w1,w2,w0,w3],[w26,w9,w6,w2,w0,w5,w3],[w26,w9,w6,w2,w5,w3],[w26,w9,w4,w33,w2,w5,w3],[w26,w16,w2,w0,w5,w3,w39],[w26,w6,w2,w0,w5,w3,w113],[w26,w6,w2,w0,w5,w3,w39],[w26,w6,w2,w0,w3,w8],[w26,w6,w2,w56,w5,w3],[w26,w6,w107,w0,w5,w3],[w26,w6,w14,w0,w5,w3],[w26,w4,w33,w107,w0,w5,w3],[w26,w4,w7,w2,w0,w5,w3],[w26,w4,w7,w2,w0,w3],[w26,w4,w7,w2,w0,w3,w8],[w26,w65,w2,w0,w5,w3],[w26,w44,w2,w0,w5,w3],[w164,w4,w1,w2,w0,w5,w3],[w164,w4,w1,w2,w0,w3,w8],[w29,w6,w7,w2,w0,w3],[w48,w6,w7,w2,w0,w3],[w48,w4,w43,w1,w2,w0,w8],[w48,w4,w1,w2,w0,w50],[w290,w6,w1,w2,w0,w5],[w166,w4,w7,w1,w2,w0,w3],[w168,w6,w1,w2,w0,w3,w8],[w168,w4,w1,w2,w0,w3,w8],[w294,w4,w1,w2,w0,w3,w8],[w9,w122,w6,w1,w2,w5,w3],[w9,w122,w4,w1,w2,w5,w3],[w9,w75,w1,w2,w5,w3],[w9,w6,w4,w7,w2,w0,w3],[w9,w6,w104,w2,w5,w3],[w9,w6,w327,w2,w0,w5,w3],[w9,w6,w145,w2,w0,w5,w3],[w9,w6,w92,w2,w0,w5,w3],[w9,w6,w36,w2,w0,w5,w3],[w9,w6,w7,w2,w0,w5,w3],[w9,w6,w7,w2,w0,w3],[w9,w6,w7,w2,w0,w3,w8],[w9,w6,w1,w2,w30,w5,w67],[w9,w6,w1,w2,w47,w5,w3],[w9,w6,w1,w2,w34,w5,w3],[w9,w6,w1,w2,w22,w5,w3],[w9,w6,w1,w2,w22,w3,w8],[w9,w6,w1,w2,w0,w67,w8],[w9,w6,w1,w20,w0,w5,w3],[w9,w6,w1,w20,w5,w3],[w9,w6,w1,w14,w30,w5,w3],[w9,w6,w1,w14,w0,w3,w8],[w9,w59,w1,w2,w5,w3],[w9,w4,w1,w2,w30,w5,w67],[w9,w4,w1,w2,w47,w5,w3],[w9,w4,w1,w2,w34,w5,w3],[w9,w4,w1,w2,w22,w5,w3],[w9,w4,w1,w2,w22,w3,w8],[w9,w4,w1,w2,w0,w67,w8],[w9,w4,w1,w20,w0,w5,w3],[w9,w4,w1,w20,w5,w3],[w9,w4,w1,w14,w30,w5,w3],[w9,w4,w1,w14,w0,w3,w8],[w9,w1,w2,w30,w5,w110,w3],[w9,w1,w2,w30,w5,w53,w3],[w9,w1,w2,w0,w5,w3,w135],[w9,w1,w2,w0,w5,w3,w66],[w58,w6,w1,w2,w0,w5,w3],[w58,w6,w1,w2,w0,w3,w8],[w58,w4,w7,w1,w2,w0,w3],[w58,w4,w1,w2,w0,w5,w3],[w58,w4,w1,w2,w0,w3,w8],[w64,w6,w36,w2,w0,w5],[w46,w6,w7,w2,w0,w3],[w46,w6,w1,w2,w0,w18,w8],[w46,w4,w7,w1,w2,w0,w3],[w205,w6,w1,w2,w0,w5],[w205,w4,w1,w2,w0,w5],[w295,w6,w1,w2,w0,w5],[w206,w6,w1,w2,w5,w3],[w206,w4,w1,w2,w5,w3],[w207,w4,w7,w1,w2,w0,w3],[w16,w6,w7,w2,w0,w3],[w16,w1,w2,w0,w5,w3,w135],[w16,w1,w2,w0,w5,w3,w66],[w16,w1,w107,w0,w5,w3,w39],[w16,w1,w14,w0,w5,w3,w39],[w75,w1,w349,w0,w5,w3],[w75,w1,w14,w0,w5,w3],[w298,w4,w128,w1,w2,w0,w3],[w19,w6,w7,w2,w0,w3],[w19,w6,w1,w2,w22,w0,w3],[w19,w6,w1,w2,w0,w18,w8],[w19,w4,w31,w1,w2,w0,w3],[w19,w4,w127,w1,w2,w0,w3],[w19,w4,w7,w1,w2,w0,w3],[w19,w4,w7,w1,w2,w0,w18],[w19,w4,w7,w1,w237,w0,w3],[w19,w4,w7,w1,w27,w0,w3],[w19,w4,w1,w2,w22,w0,w3],[w19,w4,w1,w27,w0,w3],[w19,w7,w1,w2,w0,w3,w38],[w6,w125,w1,w2,w0,w5,w3],[w6,w125,w1,w2,w0,w3,w8],[w6,w54,w4,w1,w0,w3,w8],[w6,w54,w1,w0,w3,w8],[w6,w11,w7,w2,w0,w3],[w6,w40,w7,w2,w0,w3],[w6,w40,w1,w2,w22,w0,w3],[w6,w4,w31,w7,w2,w0,w3],[w6,w4,w45,w2,w0,w8],[w6,w4,w45,w14,w0,w5,w3],[w6,w4,w7,w78,w2,w0,w3],[w6,w4,w7,w2,w22,w0,w3],[w6,w4,w7,w2,w0,w18],[w6,w4,w7,w14,w0,w3],[w6,w4,w7,w27,w0,w3],[w6,w4,w1,w2,w0,w50,w8],[w6,w4,w1,w20,w0,w3,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 239) (nx := stop_x_5) (decHints stop_P 3110 [0x323e39b59c875215,0x13e55e082e07e323,0x1303032e5f0f5851,0x110e081353538383,0x19b180e58176f85b,0x80e1335831330331,0xdf22880e581e10e0,0xf8b581f5a2f2b590,0xd92ffc2b8b65d581,0xf2b051dfaca2f2b5,0x209b211570df0a,0x1df5005500880077,0x1015580e6b001077,0xdf10010e58018bb1,0x92fa81dffc4b8e61,0xca2fc81df2b8848f,0xc570df391df2bada,0x2b1c8b08b005f8b1,0x243f2b1c8b61c43f,0xb051df7eb770bb00,0x7700209b212211,0xbb1080e6b1050508,0x48f7710010e58018,0x6c1c43fb81df2b88,0xe7c6f5e7ce571e5,0x70df51f51fb2f575,0x5a0df9b023235e56,0x5f559b87780e09b0,0xe9b0e1f09b0e09b2,0xe59b23a3252351f2,0xa6f96f9b0e09b9b0,0xb59b8779b7889b55,0x59b0e59b190df3e9,0x4a0df9b0e012120e,0x8bc0e7c2f80e09b0,0x9b09b0053f55f1f8,0x9bbc9bbc86f78f00,0x8a22a05001313b2f,0xd050e00d0a00877,0x550e0130315130e5,0x77872f9b9bf1f050,0x6f050e0cbe1f0e08,0x1100110e590ff4fb,0x110e590f330088,0xb4f270df33008855,0x90df85b11e58b8b5,0xe59b12d1f2151252,0x8559b9b015f0f1f0,0xfcb59b889c0e763f,0x59b9b0e59ccb9c73,0xb59c21128721559c,0x532539b59c587219,0x9c5b2e05b3532321,0x9c55b78789b52525,0x533232153250e355,0x525259c5b4e05b33,0xb33559c55b78789b,0xc80df85b7e785b85,0x7e4f9b9b86f85b5b,0xf787e4ffdfdb6f3e,0x83f35f779bfd9b73,0x3580e39b1e3222e7,0x6f05b00d2f9b009b,0xf9b5b5b9b5b330d,0xcc61df75b5b9b5b3,0xf80df1b1b5b8bfca,0xf2b2b1e7fcbb8b8b,0xcfcbbe6ffcfcf80d,0x91f78bbbbfcbbbbf,0xc4f0d25c4f87591f,0xd0d2252eac4f93f,0xe50d93f5c4f0dc4f,0x25d2a90df5d93f20,0x82212e0293fa90df,0x50e00e58011088bb,0x80550bb5dbbbb3e0,0x6b2bdd8b62bbb85d,0xf2b0b6b2bdd8b62b,0xbbb2b0e6b0cf2bfb,0xb0e2b6b2b6b2b6b6,0x1db06b8726b0e2b7,0x1582fdb883e12288,0x55880e5811e2fdb1,0xb9c45fd1f2d4f300,0x8226b6b9c9c530f9,0x1bf9b9b22db25228,0xb0e59c59ba59b59c,0x8ff8f24b724b7559,0xfb3fc5f7bff2f2be,0x7f55f139b44f1b7,0xf9b29f19f19b18bf,0xb8ba80df65f8ac77,0x1101014c80e103f2,0xe5803f50e8ad800,0x9f06fc3fdb0e7f9b,0xa80dfc3f77f119b4,0xf5d3f03fcb02f49d,0x5231df59dcb4e569,0x3fcb503f8f2f8cb5,0xf17f546f46f0ecb1,0x6f513f2b89f955e3,0x55531df59dcb4e51,0x46fcbcb558b3f8cb,0x9b02f731df95546f,0x3cf9b04feaf10c9f,0x4f84ff3f58ac09b1,0x4fa8f58ac09b6cf1,0x39b23f485b9b75f1,0x551df4e127f0e0db,0xf83a1f11014c80e1,0x47f14fd3f1e58885,0x895f1e51e865f55f,0xf033583bcf9b0e58,0x61dfc3f12f12f27,0xdf8e185fad02fcb8,0xf14f5114c84e1961,0xe8b8f0e865f12f37,0x50e82bf88e3f2e51,0xe1a61df0e13e582e,0xf971df12f1019b80,0x14f17f58857f8012,0x811867f04f12f12f,0xdfac4e81e51e80e5,0xb0e8ad20f8bb8091,0xbac88b8f57f813fc,0x77f031291df9b0ec,0xdfad27f00119b8af,0x9b1a1df1a91df991,0xf2e81a1fa80df47f,0xfac0e8b91df1e820,0x95f07f75f5b85a1d,0xc0e85bacac882bf8,0xcbcb24fcbaccb88a,0xf6a1dfc91df20f8,0xb0e1ba5f5b8867f2,0x1b070df070df5bf2,0x7d8f34f2b0c1e71b,0xbb2b76bfe6fc1f3e,0xfb5facbb79fcb8bb,0xfac5b799f85b5bf2,0x670df1d5b391dfb3,0xebb0afbba81df4b,0xb1d1dbb1d670df5d,0xe2b7d62b0d2b0eb,0x57b557d1e62b2b0d,0x7b7cb32f7b7cbd5f,0x60dfacf7b2f32f7b,0xe57577851df3e7c,0xb51f7b32f1e55b5b,0xf55b391df5576e57,0x8bbbb051dfbb670d,0xdf0e755bb55bb665,0xe5750e7fcf3e7151,0x57b7b51f32f0e570,0x9b77251df74e57de,0xb32f7b7b1e757577,0xfbb776e575d5f7b7,0x70df5d4b4b0ebb0a,0xf07b09f0078f4e56,0x8776b006b220580d,0x1df06b2571df556b,0x9b0e6b06b226b0b7,0x555f97f9b9b51f5e,0xe1fa7f87f691df50,0x1df5139b07b891df,0x1f54f97f0a1df3f9,0x9b009b39b480df0b,0x9b5b5b9b885b5b7b,0xf9b0e7ba7f0e7b9b,0xf5fe5f7b9b9bca0d,0xf6b26b07f54f1e7b,0x31f9bc90df7b0015,0xdf9b20786b006b0,0xb8a1df361df9b019,0x9b7889b558c6b9b9,0x9b2250a0a259b877,0xe59b190df3e9b51f,0xf5b30559b1e59ba1,0x77006b09b0c90d,0xe01221261df05088,0x31f31f7b80f7b7b1,0x60f8b7b80f7b7b00,0x5f000e7b80f7b0e0,0x3f9d9d107895d006,0x2b59692b2b0e9660,0xdfeb44881e1552e6,0xeb080df558811080,0x2e180080100e5818,0x9911502200e80e58,0xcacfcac9989886b8,0xe6896880e91186ba,0x6896880e91220e10,0xdfd7f21876b5110e,0xd8b62b0d2b72f890,0x2b0e92b8b2b8b667,0x93f6b98b96b790df,0xb770df58bb4f62b6,0xb2e6b1c5228bb4f6,0x5cb1e590f6b5f4fc,0xe62ba9692b0e9a0e,0xe0c992b2b2e9552,0xc992b2b0e90d6b0d,0x30c790d6b0d0d0c0,0xe5a2bfaf31f33b3b,0x1f3331f352288331,0x4f39f1e5cbcb87f3,0x1e355cb1e590fa5f,0xd2b00af4ffaf31f,0xa8bfafa2b2b690df,0xdf2b3300a1c8b1e,0x5f58b52b2bb4f07,0x2129212558b1e58b,0xf9f09b050bbf6b2,0x100c71df00150807,0x559d7b9d7b7b001,0xe59d57b059d7b0,0x6b0706b2206b050,0x7b0e6b3312216b05,0xb060f80f7b336bdb,0x1ebc3f000e7b80f7,0x291df03349f06feb,0xdb00ad0e7f114480,0xb0e1cad82f06fdb0,0x81180e910e0118b8,0x890df6b216b221e5,0x242f12242f33f120,0xb2babf62b642f212,0xb6616f2b62b669f2,0x62b2b0e9698e8f82,0xb9d107820020e51e,0xb8b2b2b66d3f9d56,0xf67b9b552b2b0e92,0xba4f3b279b8b3a0d,0x8b8b52f605bb52f8,0x8b8b81fbb818f08f,0xdd9d8b1023b3b278,0xf9f9b9b055aa9ddd,0xf156b877b5f7889d,0xdebf115058f0f21d,0x6b9dcb9d031dfcbd,0xa55f7f9d131df2e5,0xe3f1e5cb0e59d55d,0xdde41df0033f1078,0xa528f17f9ddddd9d,0x2b5d05d2b08f5dbb,0x90df009b2b5dbb5d,0x8fddb90df009bddb,0xdf18fe0f1bbe0f52,0x2e2b74b5cb42ff21,0xb2b1e8bbb1e71b1b,0x8bd8f8ba2f8b41f8,0xb782bbb941f79f1e,0x613f79f031dfcb8b,0x1e62b9668c5f82b6,0x5d92b32d92b5b0e5,0xdd339bdd339b2b5b,0xb75cb42f15be0f55,0x1b1b8b1b1b0e2b74,0xf8b2b0e8b5b5b1e7,0x1e8b5bf8b43f8b41,0xf85b7875b941f99f,0xfddfbfaa0df02f99,0x66f74b0dd0cfaa0d,0x9bf3f66f1cf10780,0x3f6a0df1cf137802,0x6b66f74b9a8f66f5,0x1eb10123f66f1378,0x6b220e00e5880e91,0x12216b5533f6b778,0x6beaf9b0e6b09b,0x9b980df60f80fb9f,0xfa9f9b9bd5f9b80f,0xb990dfa9f2cf1004,0xe9101108b6b00e29,0x811091e10e581180,0xe581180e910110e5,0x2b0e9694b7d4b2b0,0x9664b7d4b2b551e6,0x6b1287bbf551e62b,0xb6bd7f09b6b55f1f,0xf06b156b886b0e76,0xb1e6b4cf1150e71d,0x141df556b0e5f4fc,0xb55cb1e590fa5f4f,0xac886b89989896b6,0x6b899898986b0e2b,0x87b3b86b0e2bac88,0x886b0e76b6b1e07b,0x9b6b12211cf556b,0xcf006b78f9b0e6b0,0x2f9bbc9b64fbcbc5,0xf5cb014f26f9b9b3,0xf8bb064fd4f78fe9,0x4f9b490df26f341d,0xd4f07b0cbe70df06,0xb007b6b8707b87b0,0x90df064f8cf26f85,0xf7bc2f7b6b87b9b4,0xb7cf86fbc5cf9bdb,0x9f0e7b9b00d4f04c,0xdf1e7bbc778b7b5,0xa0dfbc7b7bbb7b9a,0xb941dfd9f7bbcbcb,0xcf007b075f8cf1e7,0xdd5b70df14b7dd69,0xb7b70dfe41df2187,0xbcb7b77b77acf7b7,0xf251df0e7cbcb88c,0x252577cbcb77151d,0xdfcb0e6b010f255,0xf6b9b6b006b0e5c6,0x68f06b1008776bd7,0x590fa5f4f1af1150,0x302302326b55cb1e,0x6b336bdb7b0e6b03,0x10506b0706b00220,0x7bbc7b0bcbc7b122,0xd4f00dbdb27f000e,0x28706b06b59c6b00,0xb751df833119c9c1,0xbb0805053344cb8c,0x55f0f58222e05050,0x51df651df1b1b81b,0x8b0206b6b9b5b307,0x6b06b56bdb9c0287,0x8cb2af8330e129c0,0xbb08097f026f3355,0x5822cb3af2e05050,0xb7711004c0855f0f,0xb6b5b6bfc876b6b5,0x6b7b6b1e77b6b7b6,0xe79bf786b7b6b7b,0x5b7785f2af1e7ccf,0xdfdcbf7221df775b,0xe77b9b7b5cf5b5bf,0x8bb7b87bfd7b1af1,0xe7d51dfc51df1e78,0x531df485b95f3af1,0x88bcfe7f12f03cf3,0x4afccf0e7b99ffc]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w6,w4,w1,w20,w5,w3,w18],[w6,w4,w1,w60,w0,w5,w3],[w6,w4,w1,w108,w0,w5,w3],[w6,w4,w1,w14,w0,w18,w8],[w6,w31,w7,w2,w0,w5,w3],[w6,w31,w7,w2,w0,w3],[w6,w31,w7,w2,w0,w3,w8],[w6,w224,w2,w0,w5,w3],[w6,w104,w14,w0,w5,w3],[w6,w226,w2,w0,w3],[w6,w92,w2,w0,w5,w3],[w6,w36,w2,w34,w0,w5,w3],[w6,w36,w2,w34,w5,w3],[w6,w36,w2,w0,w5,w39],[w6,w36,w2,w0,w3,w8],[w6,w36,w2,w97,w5,w3],[w6,w36,w106,w0,w5,w3],[w6,w36,w14,w0,w5,w3],[w6,w173,w2,w0,w5,w3],[w6,w45,w2,w0,w8],[w6,w45,w14,w0,w5,w3],[w6,w7,w78,w2,w0,w3],[w6,w7,w94,w2,w0,w3],[w6,w7,w2,w22,w0,w3],[w6,w7,w2,w0,w3,w39],[w6,w7,w2,w0,w3,w38],[w6,w7,w2,w0,w18],[w6,w7,w2,w0,w18,w8],[w6,w7,w14,w0,w3],[w6,w7,w14,w0,w3,w8],[w6,w7,w27,w0,w3],[w6,w7,w27,w0,w3,w8],[w6,w1,w2,w176,w30,w5,w3],[w6,w1,w2,w30,w0,w5,w135],[w6,w1,w2,w30,w0,w5,w66],[w6,w1,w2,w30,w5,w67],[w6,w1,w2,w242,w0,w5,w3],[w6,w1,w2,w355,w0,w5,w3],[w6,w1,w2,w356,w0,w5,w3],[w6,w1,w2,w177,w0,w5,w3],[w6,w1,w2,w34,w5,w3],[w6,w1,w2,w34,w3,w8],[w6,w1,w2,w22,w0,w114,w8],[w6,w1,w2,w22,w18,w8],[w6,w1,w2,w0,w50,w8],[w6,w1,w2,w0,w360,w5,w3],[w6,w1,w2,w0,w180,w3,w8],[w6,w1,w2,w0,w86,w8],[w6,w1,w2,w0,w67,w8],[w6,w1,w2,w0,w113,w8],[w6,w1,w2,w0,w61,w8],[w6,w1,w106,w34,w0,w5,w3],[w6,w1,w106,w34,w5,w3],[w6,w1,w106,w97,w5,w3],[w6,w1,w20,w0,w5,w3,w39],[w6,w1,w20,w0,w5,w3,w186],[w6,w1,w20,w0,w3,w8],[w6,w1,w20,w56,w5,w3],[w6,w1,w20,w5,w3,w18],[w6,w1,w60,w0,w5,w3],[w6,w1,w108,w0,w5,w3],[w6,w1,w14,w47,w0,w5,w3],[w6,w1,w14,w34,w0,w5,w3],[w6,w1,w14,w34,w5,w3],[w6,w1,w14,w132,w0,w5,w3],[w6,w1,w14,w22,w0,w3,w8],[w6,w1,w14,w0,w109,w3],[w6,w1,w14,w0,w182,w3],[w6,w1,w14,w0,w183,w3],[w6,w1,w14,w0,w111,w3],[w6,w1,w14,w0,w112,w3],[w6,w1,w14,w0,w18,w8],[w6,w1,w14,w97,w5,w3],[w123,w4,w7,w2,w0,w3],[w103,w4,w7,w1,w2,w0,w3],[w103,w7,w1,w2,w0,w3],[w103,w1,w2,w0,w5,w3],[w103,w1,w2,w0,w3,w8],[w210,w4,w7,w1,w2,w0,w3],[w69,w4,w7,w2,w0,w3],[w69,w36,w2,w0,w5,w3],[w124,w1,w14,w0,w5,w3],[w124,w1,w350,w0,w5,w3],[w125,w4,w1,w2,w0,w5,w3],[w125,w4,w1,w2,w0,w3,w8],[w91,w4,w7,w1,w2,w0,w3],[w91,w4,w1,w23,w22,w5,w3],[w91,w4,w1,w23,w22,w3,w8],[w11,w4,w129,w1,w2,w0,w8],[w11,w4,w7,w1,w2,w0,w61],[w11,w4,w7,w1,w27,w0,w3],[w11,w49,w44,w2,w0,w3],[w11,w65,w25,w2,w0,w5],[w11,w7,w1,w94,w2,w0,w3],[w212,w4,w7,w1,w2,w0,w3],[w307,w4,w1,w2,w0,w50,w8],[w310,w4,w1,w2,w0,w247,w3],[w40,w4,w31,w1,w2,w0,w3],[w40,w4,w43,w1,w2,w0,w8],[w40,w4,w1,w23,w22,w3],[w4,w220,w7,w1,w2,w0,w3],[w4,w221,w1,w2,w0,w5,w3],[w4,w221,w1,w2,w0,w3,w8],[w4,w144,w65,w25,w2,w0,w5],[w4,w126,w49,w44,w2,w0,w3],[w4,w31,w7,w1,w2,w0,w184],[w4,w31,w7,w1,w130,w0,w3],[w4,w31,w7,w1,w27,w0,w3],[w4,w31,w1,w2,w22,w18,w8],[w4,w31,w1,w2,w0,w184,w8],[w4,w31,w1,w2,w0,w114,w8],[w4,w31,w1,w130,w0,w3,w8],[w4,w31,w1,w27,w0,w3,w8],[w4,w33,w1,w2,w177,w5,w3],[w4,w52,w7,w1,w2,w0],[w4,w52,w7,w1,w2,w0,w8],[w4,w52,w1,w2,w0,w50,w8],[w4,w52,w1,w2,w0,w8],[w4,w43,w7,w2,w0],[w4,w43,w7,w2,w0,w8],[w4,w225,w1,w2,w0,w5,w3],[w4,w225,w1,w2,w0,w3,w8],[w4,w127,w1,w352,w0,w3],[w4,w128,w1,w353,w0,w3],[w4,w92,w1,w2,w0,w8],[w4,w129,w1,w2,w0,w8],[w4,w44,w7,w2,w0,w3],[w4,w227,w1,w2,w22,w0,w8],[w4,w7,w1,w146,w0,w3],[w4,w7,w1,w105,w2,w0,w3],[w4,w7,w1,w231,w2,w0,w3],[w4,w7,w1,w2,w22,w0,w114],[w4,w7,w1,w2,w22,w18],[w4,w7,w1,w2,w0,w50],[w4,w7,w1,w2,w0,w151],[w4,w7,w1,w2,w0,w86],[w4,w7,w1,w2,w0,w61],[w4,w7,w1,w13,w0,w3],[w4,w7,w1,w13,w0,w3,w8],[w4,w7,w1,w13,w3],[w4,w7,w1,w13,w3,w8],[w4,w7,w1,w27,w22,w0,w3],[w4,w7,w1,w27,w0,w18],[w4,w1,w105,w2,w0,w5,w3],[w4,w1,w105,w2,w0,w3,w8],[w4,w1,w23,w22,w114,w8],[w4,w1,w23,w86,w8],[w4,w1,w20,w56,w5,w3],[w316,w7,w1,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 239) (nx := stop_x_5) (decHints stop_P 2473 [0x1df1b1bd70df8b2b,0x731df2b4b4b4af65,0x4f2b4b4b061dfad8,0xf751dfe4f8161dfe,0x211287161df4af2a,0xb61df6ba9b559c12,0xf59b9c561df9b06b,0x89c0e7661df855f7,0x1150e2461df159b8,0x9b0e59ccb9cdcfcb,0x87559b0e59c59ba5,0x80e922a9b559c512,0xf992b0e9110e5899,0x86b1e0fc6b0e2b74,0xe01e11e50e86bdc8,0x2e101e13e5851e17,0xb0550bb52fbbbb66,0x38f0e05505552f58,0xbb0e900bb1dbb800,0xe900bb81d801d90,0xbb88b800e1338b98,0xe5822011080e6b22,0xbb0e906600110010,0x500e580509003359,0xdfbb0ad9080e91e0,0xd9980e900bbbbe61,0xbb6bbbbb48fbb8ba,0xe5bb05bb0e90220,0xb271dfbb88005500,0xf00341df1e58cb8b,0x585250025113e52c,0xb5005bb0082e5f0f,0x1df2bbb2b2b881b1,0xb271dfbbbb1e2b17,0xb51f9b1e09b6bbbb,0xb9b8b00ebf4cf9b9,0xe79b809b09b8b8b9,0x9b9b55861df889b0,0x1f0e9b262f09b022,0x121df37fecf9b9b5,0x9b7b06b7b9b7b7b0,0x50671df070809b,0xe7b9b7b2d2f0e022,0xb9b9c6af9b47f000,0x1df28f533f6b5af6,0x878a59b525259c88,0xdf1009b0e59c59b7,0x80050051150e2871,0x18bb0e10115588bb,0x7008010e589b2020,0x101887b801500510,0x10e589b2020187b1,0x26f0150051070080,0xbb381dfbb8800ecf,0x1dfbb85002e58cb8,0x5520022e5cb8bb98,0xe5004c583e5f0f58,0x26f8cbbb8000e10,0x81102202cbbba9f0,0xb008009b0855f0f5,0xe02205050e0511b,0x6b7877b6b51f6b22,0x86bbb6b031df6bfc,0xffcfc561dfc7f2e7,0xbb88e7081df5e751,0x70e6bb8f8bb381df,0x7181df2e79b71e6b,0xfc6b6b6af57fbb5e,0xf3e77b7b9b5cf0e7,0xdffdfd141df7321d,0xbdcf7878bbbb8131,0x1df481df5e79bfd9,0x8bb981dfbb88e768,0xf7421df777b7b2bf,0x7fd9b78b9f7b7b5c,0xb5e7781df581df5e,0x7fd7b7b881df67fb,0xb003b0cf3bfbf00e,0x5050e0800bb5dbbb,0xe9000e274b274b0,0xe0bb4b5d4b0550bb,0x771df0505bb0e6b1,0xdf005005bb85d800,0xe05122f871df071,0x9b881e0bbcbbbbb,0x81005012f0bb009b,0x9f12f231df58820f,0x5811971df12f0e1c,0xfe9f21155221e80e,0xbe0f7b7b00542f5a,0xc71df050038f057,0x110080855e0f57b0,0xf05bbe0fbbbb0022,0xf5bb0058f050038,0x220e0110e080855e,0x71df0505bb0e6b00,0x2211080e5bb00e,0xb0068f0505bb0e6b,0x1df74b2211080e5b,0x1d6b0bb0e900bba8,0x9bb0e91e0bb85d80,0xbb8fc80fc6b033fc,0xbbbaf8b2b8b006b0,0xffc8877be81df72b,0xdf181df2e76bf779,0xbcbfce81df1e7081,0xcd81dfcbbbf81dfb,0x34f2b2b8b2b8b77f,0xb2b880df1e2b1b1b,0xdffcfcbb2b72b772,0x2bc1f2b8b2b2bd70,0xb2bac2b2b171df3e,0xbb77bbbbf81dfbbb,0x89f2b84b4b88ad2b,0x2b8872b7ac1e8ac8,0x4f88091df8f90df8,0xb2b771e2b4b4b2be,0x78bbbb191dfbbbb2,0xd9bbc81df78b81df,0x85d8bb1d6bbbbb91,0x87d81df6afbb6bbb,0xb7b886b886b86bbb,0xdc6b886b86b770e2,0xb87b7bfc7b886b6b,0xfc7b886b88989777,0xb886b88989777b7b,0x886b86b777b7bfc7,0xb87b7bfc7b880e6b,0xbcb88cbe4f778cb7,0xdfbbcbbbbb271dfb,0xbbf81dfcb0ebb381,0xbbb88bbbb191df1e,0xb6b92b92b92b977b,0xb2b2b82b82b2b6b2,0x86b0e20226bbb6b6,0xb006b006b6b02255,0xe7b80f7b060f80f7,0x6f6b6b872077f000,0x9b51f806b8c9b6b9,0xe9b84f2e9b6b6b8,0xe9ba6f78f0e9b78f,0x84f84f9b9b51f0,0x51f2e9b6b9b4b0e9,0xe9b80e6b0084f6b,0x84f9b9b51f0e9b6b,0x7bf9f02187006b0e,0x7b83320225b70df0,0xb09f03303522889d,0xd57b059d7b005007,0x5881fad85000e59,0x4b1b1b005581f58b,0xb880e2b8b1e84b88,0x74880e2b8b3e81b1,0xd21874b70dfdd14b,0x6b12bbf22b70dfd,0xb7b50fdb40b0b41b,0xcb1c51450fdb1c40,0x85b39f706b131f54,0x33591dfb6f1afa7f,0xb4fdc3e011008855,0xb8baa01e58b058b5,0xa690df0d0db22008,0xb1ea8badbdba0edb,0xd6f010f8beaf31f8,0xeb0308b6b1331f23,0x1d4f35b0e70df0db,0x80df080df4080df,0x4f7b7bd4f5b5b8af,0xbd4f0b0b7b0e47bd,0x5b7bdb0e7bd4f7b7,0xb7b50fecd4fd4f5b,0x5b50f5b50fec50f5,0x137831f2261df0ec,0x26b2216b20031f8b,0x158bdb71f8b7a2a1,0xb461df5290df85b,0x22fd1fcb136f730f,0x3fcbcb7845f661df,0xfcb87cb1bfdcf9c6,0xb55711dfcb5b9c73,0x22f5136f757b0df9,0xb9ccb7822f5136f7,0xf19f991df229c87c,0x118811961df1551d,0x220e820f8e2f1a3f,0x118550e820f8156f,0xf18db1a61df0e585,0xe1db1185b56f1820,0x20f81db06f56f880,0xe5811511811220e8,0xa91df6cf3e155880,0x82e11e53e829f44f,0x50e8b91df88135e1,0xaf88ebeb113e582e,0x33181149f56f56f8,0x11440e8c91df81e1,0xb26b921e51e80e58,0xe7b887b7b6b30f6,0xd91dffd7b88770e8,0xb770e80e7b881e7b,0xe91dffd7b88fd887,0x38f508cb7b87b7b,0x555b2211883305b0,0x3305b00e5e0f55b3,0x35221188390df5b8,0x809cf122120e55b,0x31550e85b82e3105,0x3310e580e3185b0e,0xf3db24129b071df1,0xfcf7851df7b7b522,0x5b2e79bcb0e75b77,0xb7788c6f5b0e7cb7,0x25f9bdb2571dfcbc,0x8b671dff91df9b13,0x2cb871df9b130db2,0x305b003122f3db24,0x55b33445bcb5b5b3,0x3a1f339b35b88db5,0x38811971df1bcf00,0x1181e1440e820f83,0x2880e58e2fdb0e15,0x5b00b71df9b009b2,0x1df9b5b330691df0,0xb30f9b5b5b229b89,0x85b5b9b5b3300f39,0x305b00c71df50533,0x1e31e55b22e0f5b3,0xf5011e3855e0f55b,0x390df5b3305b0068,0x80e55b1e31e55b22,0xf7c51dfe5fd9f133,0xbfd7b591df77481d,0xe79bfd9b9c8875b7,0xe7c80dffd2e798f2,0xccb2a1df7735f5b1,0xaccb5b4a1df5bcba,0xfd9b9c88581df24f,0xb5b75bc80df0e79b,0x7cf7fd5b5b9ca5f5,0xf77bf5f9b7b941df,0x7af2e7681df7d51d,0x77b5b5bac7bc8f7b,0xdf9e79bfd9b9c75b,0x5bac783f5b4e7ad0,0x2e7b3bfac5b3a1df,0x7b5b5b7b77781df7,0x6f8e79bfd9b9c75b,0x75b5b1e75b5b0e7f,0xe7fd5b5b9c4bf5b,0x9c5b1bf77cb881df,0xfcb3af54f8cf5b87,0x77881e5bcbcb981d,0xdfcb2e5b0ecb5b5b,0x5b5b7a1df1e5b4a1,0x22f080df9b139b88,0xb50fdcdbdc50f50f,0x22f5b22f5db522f5,0xf5b22f5b75b75b5b,0x3e7b55e0f7b4e422,0xf5b55d52d1e5b1e4,0x5b5e0f5b55b5b5e0,0xb2e5be0f2e5b55b,0x2b1b1b0e2b0b0e5b,0xb2b070df1e2b1b1b,0xe0fcfc5b2b72b772,0xb7b1e0880e08c9b0,0x7b7b0e09b8b7b9b7,0x7b9b7b1e09b31f9b,0xeaf000e]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 405 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w41,w187,w4,w1,w2,w0],[w41,w10,w21,w4,w1,w0],[w41,w10,w11,w4,w1,w2,w0],[w41,w10,w4,w25,w2,w0],[w41,w10,w4,w7,w2,w0],[w41,w10,w4,w1,w2,w178,w0],[w41,w12,w4,w1,w2,w0],[w41,w21,w4,w1,w0,w3],[w41,w11,w4,w1,w2,w0,w3],[w41,w4,w1,w2,w0,w179],[w41,w4,w1,w2,w0,w18],[w188,w10,w11,w1,w2,w0,w5],[w255,w6,w1,w2,w0,w5,w3],[w256,w6,w1,w2,w0,w5,w3],[w28,w10,w11,w1,w2,w0,w5],[w28,w24,w6,w1,w2,w0,w3],[w28,w21,w6,w4,w1,w0,w5,w3],[w28,w21,w6,w1,w0,w5,w3],[w28,w102,w6,w1,w2,w0,w5],[w28,w9,w6,w1,w2,w0,w5,w3],[w28,w9,w4,w1,w2,w0,w5,w3],[w28,w9,w1,w2,w0,w5,w3],[w28,w64,w6,w1,w2,w0,w5],[w28,w64,w4,w1,w2,w0,w5],[w28,w16,w1,w2,w0,w5,w3],[w28,w6,w36,w2,w0,w5,w3],[w28,w6,w1,w2,w34,w0,w5,w3],[w28,w6,w1,w2,w34,w5,w3],[w28,w6,w1,w2,w0,w5,w39],[w28,w6,w1,w2,w0,w5,w38],[w28,w6,w1,w2,w0,w3,w8],[w28,w6,w1,w2,w97,w5,w3],[w28,w6,w1,w106,w0,w5,w3],[w28,w6,w1,w14,w0,w5,w3],[w28,w11,w1,w2,w0,w5,w3],[w28,w4,w44,w1,w2,w0,w5],[w153,w6,w1,w2,w0,w5,w3],[w17,w10,w11,w1,w2,w0,w5],[w17,w24,w6,w1,w2,w0,w3],[w17,w37,w11,w1,w2,w0,w3],[w17,w21,w6,w1,w0,w5,w3],[w17,w26,w1,w2,w0,w5,w3],[w17,w29,w1,w23,w5,w3],[w17,w9,w6,w1,w2,w0,w5,w3],[w17,w9,w4,w1,w2,w0,w5,w3],[w17,w9,w1,w2,w0,w5,w3],[w17,w64,w6,w1,w2,w0,w5],[w17,w16,w1,w2,w0,w5,w3],[w17,w6,w36,w2,w0,w5,w3],[w17,w6,w1,w2,w47,w0,w5,w3],[w17,w6,w1,w2,w0,w5,w39],[w17,w6,w1,w2,w0,w3,w8],[w17,w6,w1,w235,w0,w5,w3],[w17,w6,w1,w14,w0,w5,w3],[w17,w69,w1,w2,w0,w5,w3],[w17,w11,w49,w1,w2,w0,w3],[w17,w11,w1,w2,w47,w5,w3],[w17,w11,w1,w2,w0,w5,w61],[w17,w4,w77,w1,w2,w0,w3],[w17,w4,w333,w1,w2,w0,w5],[w17,w4,w7,w1,w2,w0,w3],[w17,w4,w1,w23,w47,w5,w3],[w17,w70,w1,w2,w0,w5,w3],[w136,w10,w11,w4,w1,w2,w0],[w136,w10,w4,w25,w2,w0],[w10,w24,w11,w4,w1,w2,w0],[w10,w35,w11,w1,w2,w0,w5],[w10,w259,w4,w1,w2,w0],[w10,w260,w4,w1,w2,w0],[w10,w158,w4,w1,w2,w0],[w10,w193,w4,w1,w2,w0,w5],[w10,w100,w4,w1,w2,w0,w5],[w10,w21,w11,w4,w1,w0,w5],[w10,w21,w4,w1,w0,w8],[w10,w287,w1,w2,w0,w5],[w10,w11,w4,w1,w2,w0,w8],[w10,w11,w1,w2,w0,w5,w53],[w10,w11,w1,w2,w0,w5,w38],[w10,w213,w4,w1,w2,w0,w5],[w10,w213,w1,w2,w0,w5],[w10,w59,w4,w1,w2,w0,w5],[w10,w59,w1,w2,w0,w5],[w10,w4,w77,w2,w0],[w10,w4,w77,w2,w0,w3],[w10,w4,w36,w2,w0,w5],[w10,w4,w44,w2,w0,w5],[w10,w4,w45,w2,w0,w5],[w10,w4,w7,w2,w0],[w10,w4,w7,w2,w0,w5],[w10,w4,w7,w2,w0,w3],[w10,w4,w7,w2,w0,w8],[w10,w4,w1,w2,w95,w0,w5],[w10,w4,w1,w2,w47,w0,w5],[w10,w4,w1,w2,w34,w0,w5],[w10,w4,w1,w2,w34,w5],[w10,w4,w1,w2,w96,w0,w5],[w10,w4,w1,w2,w357,w0,w5],[w10,w4,w1,w2,w22,w0,w5],[w10,w4,w1,w2,w22,w0,w8],[w10,w4,w1,w2,w178,w0,w5],[w10,w4,w1,w2,w0,w109],[w10,w4,w1,w2,w0,w181],[w10,w4,w1,w2,w0,w111],[w10,w4,w1,w2,w0,w365],[w10,w4,w1,w2,w0,w112],[w10,w4,w1,w2,w0,w367],[w10,w4,w1,w2,w97,w5],[w10,w170,w1,w2,w0,w5],[w55,w6,w4,w1,w14,w0,w5,w3],[w55,w6,w1,w14,w0,w5,w3],[w24,w15,w6,w2,w0,w3],[w24,w15,w11,w1,w2,w0,w3],[w24,w15,w70,w1,w2,w0,w3],[w24,w26,w4,w1,w2,w0,w3],[w24,w29,w6,w1,w2,w0,w3],[w24,w29,w4,w1,w23,w3],[w24,w9,w6,w4,w1,w2,w0,w3],[w24,w9,w6,w1,w2,w0,w3],[w24,w9,w4,w1,w2,w0,w3],[w24,w16,w6,w4,w1,w2,w0,w3],[w24,w16,w6,w1,w2,w0,w3],[w24,w16,w11,w4,w1,w2,w0,w3],[w24,w16,w4,w1,w2,w0,w3],[w24,w6,w11,w4,w1,w2,w0,w3],[w24,w6,w11,w1,w2,w0,w3],[w24,w6,w1,w2,w0,w3,w39],[w24,w6,w1,w2,w0,w3,w38],[w24,w69,w4,w1,w2,w0,w3],[w24,w4,w70,w1,w2,w0,w3],[w24,w4,w36,w1,w2,w0,w3],[w24,w4,w44,w1,w2,w0,w3],[w156,w6,w1,w2,w0,w5,w3],[w79,w6,w1,w2,w0,w5,w3],[w79,w11,w1,w2,w0,w5,w3],[w79,w4,w33,w1,w2,w0,w5,w3],[w79,w4,w25,w1,w2,w0,w5],[w79,w4,w1,w23,w0,w5,w3],[w258,w139,w4,w25,w1,w2,w0,w5],[w71,w9,w6,w1,w2,w0,w5,w3],[w71,w9,w4,w1,w2,w0,w5,w3],[w71,w9,w1,w2,w0,w5,w3],[w71,w64,w6,w1,w2,w0,w5,w3],[w71,w16,w1,w2,w0,w5,w3],[w71,w6,w1,w2,w30,w0,w5,w3],[w190,w11,w4,w25,w1,w2,w0,w5],[w35,w139,w4,w25,w1,w2,w0,w5],[w35,w26,w1,w2,w0,w5,w3],[w35,w29,w25,w1,w2,w0,w5],[w35,w29,w1,w23,w5,w3],[w35,w9,w6,w1,w2,w0,w5,w3],[w35,w9,w4,w1,w2,w0,w5,w3],[w35,w9,w1,w2,w0,w5,w3],[w35,w64,w6,w1,w2,w0,w5,w3],[w35,w16,w1,w2,w0,w5,w3],[w35,w6,w1,w2,w30,w0,w5,w3],[w35,w69,w1,w2,w0,w5,w3],[w35,w11,w4,w25,w1,w2,w0,w5],[w35,w11,w25,w1,w2,w0,w5],[w35,w70,w1,w2,w0,w5,w3],[w37,w100,w4,w1,w2,w0,w3],[w37,w21,w11,w4,w1,w0,w3],[w37,w11,w1,w2,w0,w3,w38],[w37,w59,w4,w1,w2,w0,w3],[w37,w59,w1,w2,w0,w3],[w37,w4,w104,w2,w0,w3],[w37,w4,w45,w2,w0,w3],[w37,w4,w1,w2,w47,w0,w3],[w37,w4,w1,w2,w96,w0,w3],[w37,w170,w1,w2,w0,w3],[w157,w6,w4,w1,w2,w0,w3],[w157,w6,w1,w2,w0,w3],[w158,w6,w1,w2,w0,w3],[w88,w15,w6,w2,w0,w5,w3],[w88,w9,w6,w1,w2,w5,w3],[w88,w9,w4,w1,w2,w5,w3],[w88,w6,w1,w14,w0,w5,w3],[w88,w4,w1,w14,w0,w5,w3],[w192,w6,w1,w2,w0,w5,w3],[w192,w4,w1,w2,w0,w5,w3],[w72,w9,w6,w1,w2,w5,w3],[w72,w9,w4,w1,w2,w5,w3],[w72,w6,w1,w14,w0,w5,w3],[w159,w4,w1,w2,w0,w5,w3],[w159,w4,w1,w2,w0,w3,w8],[w193,w4,w1,w2,w0,w5,w3],[w100,w15,w1,w2,w0,w5,w3],[w100,w6,w1,w2,w0,w5,w3],[w100,w4,w49,w1,w2,w0,w3],[w89,w4,w1,w2,w0,w5,w3],[w89,w4,w1,w2,w0,w3,w8],[w262,w4,w1,w2,w0,w5,w3],[w263,w4,w1,w2,w0,w5,w3],[w266,w4,w1,w2,w0,w5,w3],[w267,w4,w1,w2,w0,w5,w3],[w195,w4,w1,w2,w0,w5,w3],[w12,w15,w6,w2,w0,w5,w3],[w12,w15,w4,w1,w2,w0,w8],[w12,w15,w1,w2,w0,w8],[w12,w48,w4,w1,w2,w0,w8],[w12,w9,w6,w4,w1,w2,w5,w3],[w12,w9,w6,w1,w2,w5,w3],[w12,w9,w4,w1,w2,w5,w3],[w12,w6,w4,w1,w2,w0,w8],[w12,w6,w4,w1,w14,w0,w5,w3],[w12,w6,w1,w2,w0,w8],[w12,w6,w1,w14,w0,w5,w3],[w12,w40,w4,w1,w2,w0,w8],[w12,w4,w7,w1,w2,w0],[w12,w4,w7,w1,w2,w0,w8],[w51,w9,w6,w1,w0,w5,w3],[w51,w9,w4,w1,w0,w5,w3],[w21,w15,w1,w0,w3,w8],[w21,w26,w4,w1,w0,w5,w3],[w21,w9,w6,w1,w0,w5,w3],[w21,w9,w4,w1,w0,w5,w3],[w21,w16,w6,w4,w1,w0,w5,w3],[w21,w16,w6,w1,w0,w5,w3],[w21,w16,w11,w4,w1,w0,w5,w3],[w21,w16,w4,w1,w0,w5,w3],[w21,w6,w11,w1,w0,w5,w3],[w21,w6,w4,w1,w0,w3,w8],[w21,w6,w1,w0,w5,w3,w39],[w21,w6,w1,w0,w3,w8],[w21,w4,w36,w1,w0,w5,w3],[w21,w4,w7,w1,w0,w3],[w21,w4,w7,w1,w0,w3,w8],[w273,w4,w1,w0,w5,w3],[w32,w4,w7,w1,w2,w0,w3],[w32,w4,w1,w2,w0,w5,w3],[w32,w4,w1,w2,w0,w3,w8],[w80,w4,w7,w1,w2,w0,w3],[w80,w4,w1,w2,w0,w5,w3],[w80,w4,w1,w2,w0,w3,w8],[w277,w4,w1,w2,w0,w5,w3],[w278,w4,w1,w2,w0,w5,w3],[w279,w4,w1,w2,w0,w5,w3],[w280,w4,w1,w2,w0,w5,w3],[w200,w4,w25,w1,w2,w0,w5],[w200,w4,w1,w2,w0,w5,w3],[w90,w4,w7,w1,w2,w0,w3],[w15,w165,w1,w2,w0,w5,w3],[w15,w9,w6,w2,w0,w5,w3],[w15,w64,w6,w2,w0,w5,w3],[w15,w16,w6,w2,w0,w5,w3],[w15,w81,w6,w2,w0,w5,w3],[w15,w6,w2,w30,w0,w5,w3],[w15,w6,w2,w0,w56,w5,w3],[w15,w6,w2,w0,w3,w8],[w15,w11,w1,w2,w0,w3,w8],[w15,w59,w1,w2,w0,w5,w3],[w15,w4,w43,w2,w0,w5,w3],[w15,w70,w1,w2,w0,w3,w8],[w15,w1,w2,w244,w0,w5,w3],[w15,w1,w2,w47,w0,w5,w3],[w15,w1,w2,w22,w0,w5,w3],[w15,w1,w2,w22,w0,w3,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 405) (nx := stop_x_6) (decHints stop_P 9843 [0x3f60df53e3233233,0x1334c84e3d1f5de,0x1515155e080e0115,0x1e7573e5f0f58515,0x575e5d2f55b51e5b,0x300ce572e53e7be,0x13031513a3f51e03,0x78522505055050e0,0x90f050e0cb050087,0x29e31e21e30e20e5,0x7e15e0802e16e30e,0xe300e30e23e585,0x350e380e370e30e2,0x37c331e21e3b3f0e,0x82e00e305f335b2e,0x5576f4c875b785e0,0xe35b78554c889b,0x50e353535b3b3f53,0x50e3533232153253,0x78785525254e05b0,0x31a1f133559c55b,0x1535383831a1f103,0x883e10e34c801fe,0x73e5855e10505808,0xe7573e55b51e5b1e,0x30ffe570e572e53,0x76b5225050051e03,0x6b051150e3010087,0x1e57b050e050e0,0x3f60df105f103035,0x884e192f15353838,0x504fe10050058080,0x56e32e14c1813e58,0x80e0115023329e3,0x353151515151e35e,0x32e5f0f5852e3d1f,0xf5050e0313e34c38,0x50501100442b098,0xe58b50330088550,0x2504b070ab22050,0x58b05501e8b1e020,0xcc1df5093e00e58b,0xe1df504b4b007700,0x550bb0e91e020022,0x50141411e00e5bb0,0xe04402b2b0e0e2f,0x3300885500501051,0x101120020e590f50,0x55008800770004f,0x10e011001014f50,0xe581e1015588bb81,0xbc2ff7f61c5472b0,0xbb75bb570df555b5,0x8f5bb5577bb0e2b,0x7b7f21df5bb0e655,0x8bbbb15fbb5bb77b,0xbb55b5b0e5570df5,0xbd1011c51df105e5,0xe9103e19100880e0,0xb7d961df1e581180,0xb981fe1fbb848f62,0xb8105af62b7d48b8,0xf2b543f558b8b955,0x62f0e652b2b81fb2,0xa2f881f0058bdddd,0x81f58b3e51133998,0xdf1911f81df193e5,0x1e10199880e9b81,0x1df100e581180e91,0x33100880e0101109,0x161610e5811094e1,0x96b96692b2b0e959,0x1991335980e95959,0xb0021e12e590f1e5,0xdf5003d800ac1dfb,0x6c1df5c1df009c1,0x3f980e90011aaf3e,0xbb83d80cc1901334,0x61dde1df5c1df00,0xbb1dbb862f95105,0x1dfbb006c1df1d09,0xe95e06501dbb00ee,0x6b009003362f9bb0,0x8b01100bb81d801d,0x211008b80e0aaf,0x8b6b011338b980e9,0xe0bd8b011bb88b80,0x980e900211008b80,0x88b808b6b011338b,0x77008c1df1011bb,0x3e1df5005500880,0x15580e6b1020021,0xe581172f00e10011,0x9c1df50900110010,0x2b2b00fe1dfbb00,0x59bb0e95e02e1df5,0x500e580550090033,0x4b80ac1df3d090e0,0xde1df00fe1dffc00,0xb2f980e95e0ee1df,0x3fbb03d6b0090033,0xc1df3d0e900bbbb5,0xf99202df2b99889b,0xb9796b99f1df8f1d,0xe96b9e1f9893d98,0xbbf1fbbbb3d6bbb8,0xe05014141bb6bbb,0x89592e04402b2b,0xe590f0550190133,0x80e3bd8b32131300,0x81e08b1108b338b,0xf5b5b8b5b1e3086f,0x5b88b833c0e38b96,0xdf500e200940e240,0x2504b4b007700cc1,0xb0550bb0e91e0200,0x50e0141413e00e5b,0xe00e42b2b0e0e2f,0x3340885500441051,0xe21120020e490f50,0x770004f100e21e10,0xe011001050508800,0x1e1015588bb81010,0xb55161613b3b0e58,0x3b3b6b6652b2b0e6,0xb10086b551e06b6b,0x1beb70e590f55156,0xe5464645771b1b2b,0xb7566508f5bb0e60,0xe1bc6f1b51b77b7,0x545bb45b5b0e51b5,0x2b1c51c55161163e,0xcfaf1c662b2b1c1c,0xf16c153300889956,0x51c1e570f1e5380d,0x50f30f0e42e590f5,0xf81f1c8b81f1c55,0xb4dc1e7bdc8b50f3,0xe1b81f1b551b1b41,0xfdc58b58b1e45b6,0xb450f1e4581f7b55,0x26e450f44dc7b7b8,0x62b7d961df665615,0xb981f63f1b8e61df,0x71df62b1c43428b8,0x545548b8b91b8149,0xf0e652b2b1c1c2b5,0xf881f0058bddddb6,0xf58b3e51133998a6,0x93e1191df193e581,0x1e101880e9b81df1,0x61610e581180e910,0x996b662b2b0e9591,0x51991335980e9595,0x21e1902e590f1e,0xe0eb050eb800ebeb,0xc80eb9080e901bd3,0x10060eeb5400bb81,0xe011001d1b8b6f4,0x211008b80e0aaf8b,0x6b011338b980e900,0xe10e211bb88b80ab,0x77008c1df100e21,0xb102002105050880,0xe10011015580e6,0xe0110010e581125f,0xebeb007700900790,0xe95e0eb0eb04b1b0,0xb6b00900331c91b0,0x70e9001b1b1c1b0e,0x99bc1df3d99772e9,0x7f1df92b981b9977,0xf91b91b91b9796b9,0xb3d6bbb80e96b963,0x40bb6b1b1b83f1bb,0x1b0e0a02df50e054,0x1b81f1b1b3e0662b,0xb0550551b5113359,0xe016161005581f51,0x30e06602b2b0e050,0x1e05015010088553,0xe0eb0440e590f05,0x441c940e044ebeb,0xe4ebadebeb046b04,0x40e041c1c0e01c01,0x6b04433406c96c94,0x23130e4270df035f,0x3883377331223db2,0x30508110db33530b,0x81e31150e310e313,0xb80e3eb3213130e5,0xb1e3440808b1144e,0x39b2130e483c3eb5,0x8337733122320e32,0x25f10073f3353538,0x185b0e3133050811,0x10e581e3151180e3,0xb1c5b1c555b44133,0xd1c1d42e5b0e41c5,0xc445b45b5b2e41c2,0x1b1b5b440f5b30f1,0x161611e45b5b45b,0x592e06602b1b0e05,0xe51b150133001b1b,0x2023e00e51b05500,0xe013130082f51e0,0xd050087785225055,0xe23220e50d050e00,0xe30e212e37e27c13,0x5e0701e10e313312,0x13131e03e5757e1,0x40082f53e0202440,0x2d0540877852254,0x200a0e00e40d00e4,0xe00e42e02b0a2424,0xa0204d2009b9baa0,0x123123a004d0ea0d,0x13131131031e1313,0x803e15e03e13300,0x1231233e5855e15e,0xa131313131e1313,0x83e133441ea3e1a0,0x3e4845e11e480808,0xe41e00e42e030030,0x3e61e41e03e63e01,0xb2e41e63e41e02b0,0xf4b1227e13133e42,0x3044034b4b80e730,0x8112e05081120023,0xeb4b1227e13130e5,0x200234434b4b80e7,0xe50e481100440811,0x40e2b4b74b755443,0xe4667aa747d1e60e,0xe42e571e566aa7d0,0x1e53e70b1e50b556,0x1e5b1e43e51e7474,0x1e42e5d2f5b551e4,0x1e01e44b2e009fe1,0x131e41e03e484be1,0xe044504400130315,0x3304087785225441,0x3f050e00e40cb050,0xaa1e0a00e490f00a,0xb0aa0a0a22008b8b,0x11004402b8b00ea8,0x4334088553e05044,0xb0e48b0098f05504,0xb1229e1313004402,0x2002400e3444b774,0x12e0402e408081e1,0xe84b809fe10e481,0x484be10aa002e44b,0x29e13131e40aa03e,0x200243344b774b12,0x8111e01e408081e1,0x4b0e84b809fe10e4,0x3e484be10aa01e4,0x3131e213131e40aa,0x2f7070771e213131,0xe755b0f775e20508,0x704e216e33e21e30,0xe575de212e3135e0,0x5e312e31312e3133,0xe081e00e1be32332,0x85b5b83e31e0e2f2,0x8553d881e31c55eb,0xd0be32332de35b5b,0x1e098f2e0800e108,0xd0dfa0f80e5b83e3,0x855a0f881e38b55a,0x1fee32332be35b5b,0x1e31e41e0801e63d,0x61f4841e311441e6,0x4c313221316e32e4,0xdf3f60df134c131,0x70880d6f093f1f6,0x4c8755f78050a3f8,0x78554c88e6f55f6f,0xa3372e33e21e3d2f,0x72e0223230e20e3,0xf4c2e7220200e25e,0x722123c0e29b5545,0xe27270e20e7554c7,0xe30e212e3223c252,0x82e00e20e313315,0x58875b7812e3135e,0x133e5851e233131e,0xe21e312e31312e3,0x20e3f60df335b5e3,0xe3035e082e01e31e,0xb551bf4c875b7802,0x835b78554c880e29,0x13a052e3f2f372e3,0xe0242409b0a1e013,0xb74b74ba0aa2a2a1,0x2002003c0aa71fa8,0x414105b055e34300,0x4beb4b5354252540,0x33441d45b75b74b7,0x5b057e350e32332,0x531e525251e04141,0x5b75b74b74b30f4b,0x2332335b55b551d5,0x5b2e01d0be31d7e3,0xf51d55b55b1e35e0,0xb1d4b5b33c1e3530,0x35346e35b5b4b5b5,0x52504141405b055e,0xe45b74b74b53452,0xb055e35353233233,0x5355252500141405,0x332330e55b74b74b,0xe34323253253432,0xb532525032e05b05,0x35b3449c45b74b74,0x25341e3423313423,0x5b052e343232153,0x7833f2f35252533e,0x340e35b449c45b78,0x533232532535341e,0x2525034e05b052e3,0x59c55b74b74b5355,0xe352331352335b35,0x23131313131e1311,0xa1e48080884e1231,0x331ea3e484be10a0,0x131131031e131344,0x41e0804e12312313,0xe03e484be100331e,0x1313131e13131e41,0x41e0804e12312313,0xe03e484be133001e,0x1313131e13131e41,0x37e0804e12312313,0x13135e03e585be13,0x231431131131831e,0xc1e48080884e1231,0x1e83e484be103c03,0x1131831e1310e344,0x884e123123153113,0xe103c03c05058080,0x345e3551e83e585b,0xe33e41e02b03e6be,0x44b4361e31e41e63,0x4b009fe1345e33e,0x3e484be11e01e41e,0xb1b995b8b91e41e0,0x8b8b903fe4ffc891,0x788bb77bbfc77bb9,0x88fce4f2b2b76b6b,0xbc3ffcbbbbfcfcbb,0xfe2bbbb82b2b81eb,0x3e710015e00e2004,0x1d3f55e3fb0f7b0f,0x10e755b0f77100,0xe051e02020010011,0x852250044dc05052,0xdc055dc100100877,0x52e051e0202000e5,0x7852251e050dc050,0xdc01e5dc10010087,0xa5a550ea2a2000e5,0x77851c422524550e,0x513f51c133102208,0x51c2e50d1e51c0d5,0x4e051e02020e50d5,0x100150807052205,0x442ddc91fdcdc0,0x1fee0b5591f5dc05,0x5dc7b1e40b43e0b9,0xdc77b7dc7b91fdc5,0xdcdc7b5591fdc3e4,0x2d3e47b91fdcdc7b,0x23e450f1e455d5,0xd3f5f3f91f41f782,0xa550ea2a291f5a8f,0x8891f52200e5aa5a,0xf1001502f87741f7,0x91f5d91f41f5d5d3,0x21e591f55d6e502f,0x4525aa5aa550ea2a,0x1f78891f02202254,0x5d5513315f3f8774,0xe591f55d6e523f5d,0xf3f5c4f0d871c541,0xe50ea550ea2a2e3f,0x4f0e70d813f517f0,0xd5e3f1001502f88c,0x2f0e5c4f0dc4f0d0,0xf2ddc520e50d1e50,0xea550ea2a21c5523,0xc4f0e70d851c0e50,0xd0d5513315f3f88,0x42ddc2421e50d3e5,0xa2a2aa1e01c2523f,0xd00245242550ea55,0xa8f4452d2dc4f0d2,0x877813f51c225500,0x1000e50d55100100,0x88bb810020210e01,0xe582123e100e155,0xe01500501700801,0x8dc810020210e011,0xe582123e100e1558,0x2015005017008010,0x24042253e051e020,0x2258891f0e7dc800,0x500dc1e0513315,0x5591f5dc00e57b5,0x420241e051e02020,0x2250e050e0dc0525,0x1e5dc13310087785,0x1e323233000e5dc0,0x4f1021212111e31,0x87780e3133050811,0x1511820e32215445,0x12e3232330e581e3,0x80101e1212121e3,0xe80e75b81e313105,0x158120e322154450,0x122131310e581e31,0x4b4b007700b1f220,0x20e0220fd1df660,0x27f9b970dfbb9b1e,0x1f8c08b038c3075f,0x8b0bb8b970df8b0b,0xb1f2201221008c00,0x1df6604b1b007700,0x1b1b1e020e0220ed,0xc3085f95f1b970df,0xdf1b0b1f8c08b038,0x8c001b01b1b970,0x442b1b0e0db000b,0x33001b1b1c95f3e,0x1b1bdb1b0dbdb06c,0x7eb3630010f001b0,0x1f970dfdb095f24b,0xeb2320e3eb312231,0x23eb3434b4b33733,0xdb05b0b1f0020e32,0x3b33ceb5b0e30330,0x5b35b5bdb5b3c0e3,0x5b4bdb665b40b0b4,0xe5b4b4b5b5bebdb,0x40e5b445bdb445b4,0xb1b9b1b970df1b1b,0x970df1e1b5b2e1bd,0x5b1b1b5bdbdb5bdb,0xec25b5bd0f3e5bdb,0x7ddcfaebeb3c8ad0,0xb9a4f41f3b279b2b,0x279b202b7d0b8ba8,0xadd0baa8ba8b9a3b,0xfa8b662b2bdddd2b,0x1f9ba4f3b0dd481d,0xa8b3ea28b2a999b4,0xdda37f0ea7daaa4f,0x926262023b8ac00a,0xfa990e692b2b0e9a,0x92a99b0e9a99691d,0xb0ea6b0ea0d1ea29,0xf6197e1df18ac0a6,0x23b37f1bd1dfad1d,0xa3c02b0db80df6a2,0xeb23c0010ec2123c,0x2b70fa70faa26226,0xfa6c662b2b70f70f,0xc2a009b9b99faf70,0xa1c0ea70f2ea0d26,0xafaf0ea0d0ea0da,0xe0441e02b0adb0a0,0xedb002020a09b0a0,0xdbaaa4fa8ba000,0xbdc7baa7b7b0e0ba,0xb0b1b0b0e7bdc7b7,0xbaa1b1b0e7bdc7b7,0xb1b2e0b1e1ba4f1,0x1e0ba8ba8b1e1b0b,0x50f50faa4fdb0b7b,0x50f8b0e0b7b0b0ba,0x20e0b7b0b0bdb8b,0x279b2b7ddcf66a62,0x28ba8b9a4f41f3b,0xb93b279b202b7d62,0x70f2baa0a0a08ba8,0x81dfa8b662b2b70f,0x99b41f9ba4f00dd5,0xaa4fa8b3ea28b2a9,0x202adda47f0ea7da,0xa92626223b0e00e1,0x998afa9662b2b0e9,0xd1ea2992a99b0e9a,0xe013a6b0ea6b0ea0,0x3b47f1cd1df19010,0x1e03b1e03b1e03b2,0xa91ba4f1b1b3e066,0xb0a3b0aa1ba203b2,0xa003b003baaa4fa1,0x42adb023c0400242,0xb2b002baadbdb242,0x9b9b0eadb00e402,0xbdbadbdb002adb20,0x620eadb0ea0d0ead,0xe00e62e03b03b262,0x1b203b2001b1ba92,0x3b0ea1b0a3b00ea,0x6b6b23b23b1e03b0,0x6b0e76b6b1223e10,0x6b0e133156634b4b,0xaa7a7a0e581e1558,0x60e2b4b74b75560b,0x6557b2e61e567b4e,0x88553b3b1e03b3b6,0xe57b3b0e53b51100,0xb23b3b5663b2b7b1,0x776b1223e101ea23,0xb86b2e133163664b,0x11ea0e683e11e686,0x4b6b9e11e61ea10b,0x8600fe11e64b86b8,0xa2662663ea5e13e6,0xb2b6b1e63e51e61e,0xae61e51e62b2b6b2,0x6a00a1e61e53e62b,0xe3511e61ea23326,0x802b0881e61d1f3a,0x3360e13e613311e6,0x113312e661f68616,0x3c523b23b3316336,0x56b61614d40f5533,0x4b74b1d4b1e52525,0x133551d540f740f7,0xb53323b23b1e3133,0x525250016163b7b3,0x37b1e57b74b74b1e,0x1013b003b3313313,0xb04b3b9e11e61e3b,0xe68600fe11e63b03,0x1e3b0b3b0b3b5e13,0xb2b6b6b63b660066,0x55464462b2b6b6b7,0xb6b3b6b3b63b1e64,0xe62b663b53b51e63,0x3b3e60ba3b0ba3b0,0x6553b553b1e6a3ba,0x2b6bb8f2b2b6b63b,0x3e62bce61e53e60e,0xe6003b003b1e61e5,0x505001e603b03b3,0x53e61b2b3e1b606,0xe650053e61bce650,0xb4b66776696fb6c2,0xe9661601263b2664,0x62b59a969662b2b0,0x6696291df8b6550e,0x66568b2b0e6561df,0xb2b0e9692b8b2b2b,0x96391df8b6551e62,0xb2b2b66568b2b2e6,0xe9551e62b9662b8,0x92b90c0c92c1df2b,0x92b92b989bb9796b,0xf2b2b6b2b6b92b0e,0xb0e9fc6b0e2b880d,0xb9796b92b90c0c92,0xb6b92b92b92b9895,0xe2b070df2b2b6b2,0x7991c1df1911fc6b,0x1df5966904b4b997,0x80e9191e1293b22e,0xe10e583e16b950e9,0x4934b4b997799191,0x90e1331293b23394,0x6110e583e16b9598,0xe6561df1e690e68b,0xb8b2b2b66568b2b0,0x6551e62b2b0e9692,0x446568b2b2e6968b,0xe62b9662b8b2b2b6,0x2b99772e970e9551,0x90c1b9977992c1df,0x91b989bb9796b91b,0x2b6b2b6b92b0e91b,0x9fc6b1b1b2b1b2b,0x4b997799232df229,0x91331200234434b,0xbdb7b0db3b1e0909,0x32df226b06b007b7,0x3443886b0e76b6b3,0x6b06b06b43341331,0x7bdb7b057f0db0e0,0x991220e100db000e,0x233044034b4b9977,0x12e09090e1331200,0xeb4b1222e10e583e,0x200206604b4b80e7,0xe1811005080101e1,0xe21e10e21e10e582,0x4b9977991c1df190,0x101e1293b256604b,0xe583e10050e980e9,0xf4b122120021e10,0x33136634b4b80e73,0x1001011050811001,0x74b5db90090e581e,0x15211512532234b7,0xe5dba9b9b55122a2,0xe59b5dba559c59b3,0x2387785db6b006b3,0x25245122db211532,0x2e5db67f9b9b5542,0xb0e59c59b5524fdb,0x56c4114a2e5dbcb9,0x23b3b232234b774b,0x8b5e56c90f551331,0x4b5eb1441558b1e5,0x2534b4b30f0e730f,0x133123b3b23330f2,0xe51d55d5e55d5d55,0x204b774ba6c42241,0x9baa133123b3b202,0xea71fa8b5ea6ca9b,0xdc4b002442adb8b0,0x23b2294b4bdb0e7,0xaa0aa09b0a133120,0xf122100aa94fa9b0,0xbeb0e7eb4beb2230,0x1203c022034434b4,0xc3e0db0ad0c8f133,0x1e03c00edbad0eb3,0xb117711918b10101,0xe122113b012614b4,0x10e6834f60e8ad81,0xe13cfbe1c1f10161,0x8080101101014c80,0xe1c1f1003305440,0x580e182e05050808,0xf110114c801fe10e,0x8808801c1f1141d,0x3e585be1811e0505,0xeb001eb150058008,0x3380f9b0eebccfeb,0x711df110332af0eb,0xe8f001c440805b0,0xad0b5f3030db00ad,0x2f48b96960ad0e1c,0x161df6c5f34f62b3,0x8b2b2e6361df90e6,0xf0083bf82b6650e6,0x55aa0e2b7bf2b634,0x261df655f8f5a1e6,0x8b2b2e6771df90e6,0x63384bf82b6650e6,0x5f5a1e655aa2b2b6,0xb1df1014c8ae155d,0x8c70df8b7f810118,0x4fd5f5c5f0e4551e,0xe8c1f100e197f334,0xe8f12f12fe5f1e51,0x8b90e5811f5f54f1,0x6bbb1df791b1b998,0xfe1b7fad832f2b87,0x16e1df115114c801,0x2e51e8c7f0e81c1f,0x187f12f12f09ff8f,0x3e5852e18bf9bf7e,0x8b02df8b891e51e8,0xe70e8778b91df98,0xf6b872b85f1dfac8,0xe8ad887786bcf1d,0x880e2bac1e87bf2b,0x188c7f8f90df82b,0xc9bc12dfecec0ec1,0x4f330ec33bc9bece,0xe40ec05b080114,0xdb00d90df0e5f2e,0xeecd90df019f033,0xe1c22dfae10ecad0,0xf5114c84e1032df5,0x1f5f16bfd8f29fa7,0xa1f11e53e82e18bf,0xe1811e50e8abf881,0xd22df5e13e585155,0xe1132df1e1f22df,0x4ff32dfa1f1339b8,0x8119bf154f05bf04,0x833b5fa1fa1f19f8,0x54451e8c70df8d7f,0x81a1f31131511811,0xb4b2b2b1e51e80e5,0xb2b2bfcfecf8b0e2,0xb77b7b70d8b1b771,0xb8b2b0e8bac8bbb8,0xf3e8ba2f8b41f8b2,0xb2b2b41f06f3bfe7,0x768fe71df8b8b2b4,0x1b771b778b1b1b2b,0x5b5b8b77b7b70d8b,0x1f8b2b8b2b0e8bac,0x4bf49f3e8ba6f8b4,0x572e53e741f121df,0xe57b51e70e570e57,0xb74b770afe51e7b6,0x1e64662b2b62b2b4,0x540baa0b644666c4,0x655aa1e659f66c45,0xb78b7556650e6a0e,0x2b8b0e2b4b2b4b74,0x57aa767d3e68b62b,0xe655aa0e67d67d1e,0x2b4b74b78b755653,0x1e644668b60e2b4b,0x45540baa0b67d644,0x653e655aa0e67d66,0x7d66c640d2b74b55,0xb70d74b2b4b774f6,0xbf0e62b2b0d0e2b4,0xf1e57aa767d59f6c,0x551e655aa7d1e674,0xb4b76c667d661b2b,0xe60e2b4b70d74b2,0x45540baa0b67d66c,0x2b1b551e655aa1e6,0xe61b1b71b71b1b2b,0xaa7d44661b646440,0xa761b59f66c2e655,0xa1df77551e61e57a,0x4557b0e5756e72db,0xe57b5b5b7b455454,0xe51e7b5e57b57b0,0xb8b8bbb72e516f7b,0xe57d2b72b75bb58b,0x56565e5bb555b5b0,0xe7bb57b77b755656,0xe572e51e7ca1df0,0x33f6e57b51e70e57,0x18f28f9e5dbf7b7b,0xb52b72b75b5b7ee5,0x8f51c6564654585,0x555b555b55b5b1e5,0xb54450b5b5b0b544,0x7555b1e55b2e5455,0x7572e50e7a32df5e,0xb51f7b69f0e570e5,0xe55bbe518f516f57,0x4e5d2fbe50b750b5,0x5757751e72d9b1e7,0xb7b5528f52e7b1e7,0xb445544555b7b5b5,0xb1e55b5e540b0b70,0x2e2b1e1b775e55b5,0x2e1b3e2b4b0e2b4b,0xfe2bbe1b2b2e1b2b,0xe02a1df9b3e5b06,0x59b87782c226b233,0x3042df39b2b32df5,0xdf9b6b9b009b229b,0xdf231df0e9b6b131,0x9b7b99f7b9b00031,0xf0e9b09b09b9b79f,0xe9bd6f09b09b9b0d,0x9d8f89f9b9b51f0,0x42df4494b9793223,0x92293300e20e0929,0x9b7b09b3b3e09090,0x306b003b003b7b7b,0x42df446b8776b322,0x6b3300e26b0e302a,0x9b2e06b06b06b22,0x7b000e7b9b7b09b,0x9b9b0e0531df5bf,0x2df402df9b0e42df,0x9b2c59b0e2535550,0x3a3a259b8779b788,0x50cf5fbf9bebf225,0xb190df1e9b50e9b5,0xe80df2e59b5a2e59,0x9559b1e59be6f1e5,0x253602df99b0e09b,0x779b74b4b9b339b2,0x33a0e25445259b4b,0xe59b9ba9b9b55225,0xb3e59b59ba0e59b6,0x3702df6b9b0e09b6,0x779b7889b339b225,0x3350e250e3a259b8,0x9b9b1cf9b9b55225,0x9b550e9b1e59b6e5,0xb32232254452a1e5,0x258b4b778b74b4b8,0xb55225338b223b3b,0x8b0e58b58b4e50e8,0x1c2253450e2541e5,0x3b3b25eb4b774b33,0x1c90f55225331c22,0xa22e590f6e5380df,0x4b4b8b022022a0e0,0xb3b8b2a8b4b778b7,0xba8b8baa133122a3,0xa9b8b1ea8b3ea8,0xb3b9b22a90b0a0e2,0x20e09b2004b774b3,0x2ea9b09b0a13312,0xe01221000ea9b0aa,0x4b774beb22eb2330,0x3ceb3c22ebeb44db,0xebdbeb9bebb1f002,0x3c0eeb00ebebdbeb,0xdb8bdbb1feb3c00f,0x322312218b8bdb8b,0x220eb44db4b774b,0xb1f22eb3302203c,0xb8b0eb3c5e0db09b,0x2e000f003c0db8bd,0x302df60f02a1df,0x21e12df050880077,0x2cf60f09b0e012,0xf7b7b1e0eaf007b,0xf7b7b0e060f8b7b8,0x80f7b1e060f31f60,0x8010116bf000e7b,0x74b1222e11e01e68,0xe181e120021e64b7,0x8b6626201e10e682,0xb778b74b4b8b668b,0xb2b100123b3b2994,0xd1e8b6969ed2b8b8,0x21d3fb9f34fa9f7,0x51614b1710110112,0xe88b81122113b012,0x1010e58101100550,0xb94b4b9977994e61,0xc2b0e91001293b28,0x4f8b0c8b96c9f690,0x100e1cc10e3f6b7,0x1251614b4b117711,0x95880e91122113b0,0x1002e10e580e10e0,0x1a9f5198b10e8ad8,0xb01201010e5814b7,0x8b0e62e161122113,0x9f690e2b8b2b2620,0x68b62b55aa68b66c,0x66566767664b64b6,0x255106123b3b6622,0x786b3e010015e00e,0xb9f556b4c84c877b,0xb78554c881e01001,0x10e011e010e07b17,0x7b050500e21e0c1f,0x100877852251e044,0x50557b1e01151e0,0x801011005001e57b,0xb1222e11e0644680,0x81e120021e64b774,0xb448895e10e682e1,0x1aa66880e19110b0,0x13cf1a0e680e14b1,0x2253e0507b050501,0xe01151e010087785,0xe01e57b0501e57b1,0xd001616ad050e052,0xeb4b05505525255a,0x551d5ad7eb74b74b,0xd054e01001200200,0x5525255ad001616a,0xeb74b74beb4b0550,0x1200200551d5ad7,0x557b3e07b054e010,0x7b74b74b053b0252,0x13b20e053b0559c5,0x4e03b150e201200e,0x2557b3e07b050e05,0x59c57b7878050525,0x1150e2010e07b00e,0x50e052e05]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w15,w1,w2,w0,w245,w5,w3],[w15,w1,w2,w0,w109,w3],[w15,w1,w2,w0,w111,w3],[w15,w1,w2,w0,w366,w3],[w15,w1,w2,w0,w112,w3],[w15,w1,w2,w0,w18,w8],[w162,w6,w2,w0,w5,w3],[w284,w1,w2,w0,w5,w3],[w121,w59,w1,w2,w0,w5,w3],[w121,w4,w1,w2,w0,w5,w3],[w121,w1,w2,w0,w5,w3],[w26,w16,w6,w2,w0,w5,w3],[w26,w16,w4,w33,w2,w0,w5,w3],[w26,w16,w4,w2,w0,w5,w3],[w26,w6,w11,w2,w0,w5,w3],[w26,w6,w4,w2,w0,w5,w3],[w26,w6,w2,w0,w5,w3],[w26,w4,w33,w2,w0,w5,w3],[w26,w4,w1,w2,w0,w5,w3,w8],[w26,w4,w1,w2,w0,w3,w8],[w26,w1,w2,w0,w5,w53,w3],[w26,w1,w2,w0,w5,w3,w38],[w165,w4,w1,w2,w0,w5,w3],[w165,w1,w2,w0,w5,w3],[w29,w16,w6,w1,w2,w0,w5,w3],[w29,w6,w1,w2,w0,w3,w8],[w29,w4,w77,w1,w2,w0,w3],[w29,w4,w7,w1,w2,w0,w3],[w29,w4,w1,w23,w3,w8],[w29,w36,w1,w2,w0,w5,w3],[w289,w4,w25,w1,w2,w0,w133],[w48,w6,w1,w2,w0,w3,w8],[w48,w4,w33,w1,w2,w0,w3,w8],[w48,w4,w25,w1,w2,w0,w8],[w48,w4,w7,w1,w2,w0,w3],[w48,w4,w1,w23,w0,w3,w8],[w166,w4,w1,w2,w0,w5,w3],[w166,w4,w1,w2,w0,w3,w8],[w9,w16,w6,w1,w2,w0,w5,w3],[w9,w16,w6,w1,w2,w5,w3],[w9,w16,w4,w33,w1,w2,w5,w3],[w9,w16,w4,w1,w2,w0,w5,w3],[w9,w16,w4,w1,w2,w5,w3],[w9,w6,w11,w1,w2,w0,w5,w3],[w9,w6,w11,w1,w2,w5,w3],[w9,w6,w4,w1,w2,w30,w5,w3],[w9,w6,w4,w1,w2,w0,w3,w8],[w9,w6,w1,w2,w30,w5,w3],[w9,w6,w1,w2,w0,w5,w250,w3],[w9,w6,w1,w2,w0,w5,w3,w67],[w9,w6,w1,w2,w0,w5,w3,w8],[w9,w6,w1,w2,w0,w3,w8],[w9,w6,w1,w14,w0,w5,w3],[w9,w11,w4,w1,w2,w0,w5,w3],[w9,w11,w4,w1,w2,w5,w3],[w9,w4,w1,w2,w30,w5,w3],[w9,w4,w1,w2,w0,w5,w250,w3],[w9,w4,w1,w2,w0,w5,w3,w67],[w9,w4,w1,w2,w0,w5,w3,w8],[w9,w4,w1,w2,w0,w3,w8],[w9,w4,w1,w14,w0,w5,w3],[w9,w1,w2,w0,w5,w110,w3],[w9,w1,w2,w0,w5,w53,w3],[w9,w1,w2,w0,w5,w3,w39],[w9,w1,w2,w0,w5,w3,w38],[w203,w6,w1,w2,w0,w5,w3],[w203,w4,w1,w2,w0,w5,w3],[w64,w6,w1,w14,w0,w5,w3],[w64,w4,w1,w14,w0,w5,w3],[w204,w6,w1,w2,w0,w5,w3],[w204,w4,w1,w2,w0,w5,w3],[w46,w6,w1,w2,w0,w5,w3],[w46,w6,w1,w2,w0,w3,w8],[w46,w4,w1,w2,w0,w5,w3],[w46,w4,w1,w2,w0,w3,w8],[w16,w6,w1,w2,w0,w5,w3,w113],[w16,w6,w1,w2,w0,w5,w3,w39],[w16,w6,w1,w2,w0,w5,w3,w38],[w16,w6,w1,w2,w0,w3,w8],[w16,w6,w1,w2,w56,w5,w3],[w16,w6,w1,w107,w0,w5,w3],[w16,w6,w1,w14,w0,w5,w3],[w16,w69,w4,w1,w2,w0,w5,w3],[w16,w11,w1,w2,w0,w5,w3,w38],[w16,w4,w33,w1,w107,w0,w5,w3],[w16,w4,w1,w2,w0,w5,w3,w113],[w16,w4,w1,w2,w0,w5,w3,w39],[w16,w4,w1,w2,w0,w5,w3,w61],[w16,w4,w1,w2,w0,w3,w8],[w16,w4,w1,w2,w56,w5,w3],[w16,w4,w1,w107,w0,w5,w3],[w16,w4,w1,w14,w0,w5,w3],[w16,w1,w2,w0,w5,w110,w3],[w16,w1,w2,w0,w5,w53,w3],[w16,w1,w2,w0,w5,w3,w39],[w16,w1,w2,w0,w5,w3,w38],[w75,w6,w1,w2,w0,w5,w3],[w75,w59,w1,w2,w0,w5,w3],[w75,w4,w1,w2,w0,w5,w3],[w75,w1,w2,w0,w5,w3],[w297,w6,w1,w2,w0,w5,w3],[w208,w6,w1,w2,w0,w5,w3],[w208,w4,w1,w2,w0,w5,w3],[w81,w6,w1,w2,w0,w5,w39],[w81,w6,w1,w2,w0,w5,w38],[w81,w6,w1,w14,w0,w5,w3],[w81,w4,w1,w2,w0,w5,w39],[w81,w4,w1,w14,w0,w5,w3],[w209,w6,w1,w2,w0,w5,w3],[w209,w4,w1,w2,w0,w5,w3],[w19,w6,w1,w2,w0,w5,w3],[w19,w6,w1,w2,w0,w3,w8],[w19,w4,w7,w1,w2,w0,w5,w3],[w19,w4,w7,w1,w2,w0,w3],[w19,w4,w7,w1,w2,w0,w3,w8],[w19,w4,w1,w2,w0,w5,w3],[w19,w4,w1,w2,w0,w3,w8],[w6,w301,w1,w2,w0,w5,w3],[w6,w124,w1,w2,w0,w5,w3],[w6,w54,w4,w1,w0,w5,w3],[w6,w54,w1,w0,w5,w3],[w6,w11,w1,w2,w0,w5,w3,w39],[w6,w11,w1,w2,w0,w5,w3,w61],[w6,w11,w1,w2,w0,w3,w8],[w6,w11,w1,w2,w56,w5,w3],[w6,w11,w1,w14,w0,w5,w3],[w6,w59,w1,w2,w0,w5,w3],[w6,w169,w1,w2,w0,w5,w3],[w6,w215,w1,w2,w0,w5,w3],[w6,w76,w1,w2,w0,w5,w39],[w6,w76,w1,w14,w0,w5,w3],[w6,w217,w1,w2,w0,w5,w3],[w6,w40,w1,w2,w0,w5,w3],[w6,w40,w1,w2,w0,w3,w8],[w6,w4,w104,w2,w0,w5,w3],[w6,w4,w172,w2,w0,w5,w3],[w6,w4,w36,w2,w0,w5,w3],[w6,w4,w45,w2,w0,w5,w3],[w6,w4,w7,w2,w0,w5,w3],[w6,w4,w7,w2,w0,w3],[w6,w4,w7,w2,w0,w3,w8],[w6,w4,w1,w2,w176,w0,w5,w3],[w6,w4,w1,w2,w241,w0,w5,w3],[w6,w4,w1,w2,w47,w0,w5,w3],[w6,w4,w1,w2,w34,w0,w5,w3],[w6,w4,w1,w2,w34,w5,w3],[w6,w4,w1,w2,w132,w0,w5,w3],[w6,w4,w1,w2,w22,w0,w5,w3],[w6,w4,w1,w2,w22,w0,w3,w8],[w6,w4,w1,w2,w0,w109,w3],[w6,w4,w1,w2,w0,w182,w3],[w6,w4,w1,w2,w0,w183,w3],[w6,w4,w1,w2,w0,w111,w3],[w6,w4,w1,w2,w0,w112,w3],[w6,w4,w1,w2,w0,w18,w8],[w6,w4,w1,w2,w97,w5,w3],[w6,w4,w1,w20,w0,w5,w3],[w6,w4,w1,w14,w30,w0,w5,w3],[w6,w4,w1,w14,w0,w5,w3,w18],[w6,w4,w1,w14,w0,w3,w8],[w6,w104,w2,w0,w5,w3],[w6,w145,w2,w0,w5,w3],[w6,w172,w2,w0,w5,w3],[w6,w36,w2,w0,w5,w3],[w6,w45,w2,w0,w5,w3],[w6,w7,w2,w0,w5,w3],[w6,w7,w2,w0,w3],[w6,w7,w2,w0,w3,w8],[w6,w1,w2,w150,w0,w5,w3],[w6,w1,w2,w176,w0,w5,w3],[w6,w1,w2,w241,w0,w5,w3],[w6,w1,w2,w95,w0,w5,w3],[w6,w1,w2,w30,w0,w5,w110,w3],[w6,w1,w2,w30,w0,w5,w53,w3],[w6,w1,w2,w47,w0,w5,w3],[w6,w1,w2,w34,w0,w5,w3],[w6,w1,w2,w34,w5,w3],[w6,w1,w2,w132,w0,w5,w3],[w6,w1,w2,w132,w0,w5,w3,w39],[w6,w1,w2,w96,w0,w5,w3],[w6,w1,w2,w22,w0,w5,w3],[w6,w1,w2,w22,w0,w3,w8],[w6,w1,w2,w0,w246,w5,w3],[w6,w1,w2,w0,w5,w3,w135],[w6,w1,w2,w0,w5,w3,w66],[w6,w1,w2,w0,w5,w3,w86],[w6,w1,w2,w0,w5,w3,w67],[w6,w1,w2,w0,w5,w3,w113],[w6,w1,w2,w0,w5,w3,w61],[w6,w1,w2,w0,w109,w3],[w6,w1,w2,w0,w181,w3],[w6,w1,w2,w0,w182,w3],[w6,w1,w2,w0,w183,w3],[w6,w1,w2,w0,w111,w3],[w6,w1,w2,w0,w112,w3],[w6,w1,w2,w0,w3,w39,w8],[w6,w1,w2,w0,w3,w38,w8],[w6,w1,w2,w0,w18,w8],[w6,w1,w2,w97,w5,w3],[w6,w1,w20,w0,w5,w3],[w6,w1,w14,w30,w0,w5,w3],[w6,w1,w14,w0,w56,w5,w3],[w6,w1,w14,w0,w5,w3,w39],[w6,w1,w14,w0,w5,w3,w18],[w6,w1,w14,w0,w3,w8],[w123,w4,w1,w2,w0,w3,w8],[w300,w1,w2,w0,w5,w3],[w302,w1,w2,w0,w5,w3],[w69,w4,w33,w2,w0,w5,w3],[w69,w4,w1,w2,w0,w3,w8],[w124,w4,w1,w2,w0,w5,w3],[w124,w1,w2,w0,w5,w3],[w54,w4,w1,w0,w5,w3],[w91,w4,w1,w2,w22,w0,w5,w3],[w91,w4,w1,w2,w22,w0,w3,w8],[w91,w4,w1,w2,w0,w5,w3],[w91,w4,w1,w2,w0,w3,w8],[w11,w4,w328,w1,w2,w0,w5,w3],[w11,w4,w77,w1,w2,w0,w3],[w11,w4,w129,w1,w2,w0,w5,w3],[w11,w4,w7,w1,w2,w0,w5,w3],[w11,w4,w7,w1,w2,w0,w3],[w11,w4,w7,w1,w2,w0,w3,w8],[w11,w4,w1,w2,w47,w5,w3],[w11,w4,w1,w2,w0,w3,w251],[w11,w4,w1,w2,w0,w3,w185],[w11,w4,w1,w2,w0,w61,w8],[w11,w49,w1,w2,w0,w3,w38],[w11,w145,w1,w2,w0,w5,w3],[w11,w65,w1,w2,w0,w5,w3],[w11,w25,w1,w2,w0,w5,w53],[w11,w36,w1,w2,w0,w5,w3],[w11,w44,w1,w2,w0,w5,w3],[w11,w1,w2,w0,w5,w3,w66],[w11,w1,w2,w0,w5,w3,w152],[w11,w1,w2,w0,w5,w3,w39],[w212,w4,w1,w2,w0,w3,w8],[w214,w4,w25,w1,w2,w0,w5],[w214,w4,w25,w1,w2,w0,w133],[w40,w4,w33,w1,w2,w0,w5,w3],[w40,w4,w33,w1,w2,w0,w3,w8],[w40,w4,w25,w1,w2,w0,w5],[w40,w4,w25,w1,w2,w0,w8],[w40,w4,w7,w1,w2,w0,w3],[w40,w4,w1,w23,w0,w5,w3],[w40,w4,w1,w23,w0,w3,w8],[w40,w4,w1,w2,w22,w0,w3],[w4,w70,w1,w2,w0,w3,w8],[w4,w144,w65,w1,w2,w0,w5,w3],[w4,w144,w1,w2,w95,w0,w5,w3],[w4,w144,w1,w2,w0,w5,w3],[w4,w321,w1,w2,w0,w5,w3],[w4,w126,w44,w1,w2,w0,w5,w3],[w4,w126,w1,w2,w96,w0,w5,w3],[w4,w126,w1,w2,w0,w5,w3],[w4,w31,w7,w1,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 405) (nx := stop_x_6) (decHints stop_P 9900 [0x2118110011508010,0xb74b84b0e581e121,0x120021160607eb74,0xe683b03b3b013b4e,0x2fe182e13b03b01,0x11e61e11e3b3e686,0x5e082e010112123e,0xe03e58502fe182e1,0x112123e11e01e11,0x2fe182e15e082e01,0x11e01e11e03e5850,0x3b3b013b112123e,0x13b03b03b03b083b,0xe3b3e58502fe182e,0x1511003b3b181e11,0xbe082e050012122e,0x15015155151cb5,0x2e5f0f5851001501,0x24e00e16e04c080,0x88903fe12121120e,0x111e059590e894cf,0x1e11e03e5850e10,0x3b4b2e3b0e37e11e,0x3311e35e1815e31e,0x1102fe33e5851e31,0x1e10aa064461e819,0x1e61e80e1341df19,0xe10e682e181e11ea,0x4b774b190e122122,0x19133123b3b26446,0x11ea1e61e81e126f,0x1df0e10e682e181e,0xea1e64b0e84b8134,0xa3e68602fe182e11,0x662667e11e61e11e,0x99e41df0c996696c,0xa96b97cf6cf90c2b,0x6690c2b0e9598cf9,0xbf0e0c9941df96b9,0xb051df0e6217f6bc,0x666c62660c66d9f2,0xb959a96c90c2b0e9,0xb0e6c0c96c96b662,0xb0e96699266061c6,0xb96c92b96c0e90c2,0x6b0e6c0c596c9a96,0x9226c226690e261c,0xa96c0e90c2b0e966,0x6b96c6692b96c959,0xb6c8b6c8b596c9a9,0x6c0c2b926c2661c6,0xc5a6b6ba6c666c2b,0xc2b9acf0c2b956c1,0xcf6cf6f9f690c2b0,0xc2b599cf9a96b97,0x6b6ba59f2b0c660c,0x565656a6a52b0c5a,0xe20e6513fae9f6b,0xb0e696c0e264b4b9,0x6a0e62b55aa662b2,0xb3b2255660c62b65,0xc6bf12df336c3123,0x6151df5faf6cfaf1,0x877856b4225245a,0x331c1331c3115022,0xbcb55e9f56b022df,0xf5e5f4ffaf1c1e5c,0xb1e590f55251df0a,0x22008b8ba6ba0e5c,0xf6c5ea0d0ba0b0ba,0x8b1ea8baa1c0ea1a,0x1c6ca1c6ca662b2b,0xf45451133008856c,0x1df6c4e570f1e5b4,0x62b2b8b1e58b5555,0x120e16c570f6c556,0x364b774b1221e122,0x8082e1331200263,0xe682e181e11e01e6,0x1e64b0e84b87e10,0xe68602fe182e10aa,0x629e11e61e10aa03,0x20508b62b2b1b6c4,0x9e1df00150807052,0xd7b9d7b7b3e01100,0x851df05051e0442,0x22e05000e59d57b0,0x3310b080705220a2,0x51e00b1e0dc050a1,0xf0bdc1e050b0b0e0,0x2df09b0e00b0b91,0x70902df500e2008,0x1103142df301508,0x7b00851df50031df,0xb0e059d7b1e051e0,0xe59d57b1e01e57,0xb9d7b557b7b0e450,0xf47b447b77b5c7b7,0xb559d4e7b1e4c42d,0x2d3e7b3e47b9d3e7,0xb59d7b49d1e455d5,0x41e7b0e49d4457b7,0xa02df50e054400b4,0x442b2b0011335080,0x505000e5ad0e0500,0xc3c005581f58b1e0,0x877860f22eb12213,0xfebeb4deb1c44eb,0xb3cebdbebeb9beb6,0x1c80f9b0eeb003ce,0x1c9b1c9b060f00eb,0x6b2020e06b08b8b,0x1e012216b0506b07,0x36b336bdb7b0e6b,0x7b00bcf060f060f3,0xe8f007b00e7b80f,0xf1ceb36b06b050e,0x7060f2201221338,0xb060feb0e01c4408,0xb0eeb0e3030db009,0xb060f0ebeb1c80f9,0xe2003308b1c9b1c9,0x60f00e2002a1df00,0x12df0508070302df,0xcf60f09b0e012218,0xb7b1e3eaf007b00b,0x7b30360f8b7b80f7,0xb030360f31f60f7b,0xb5bb5f000e7b80f7,0xb87b80f880f557b5,0x40b0b41c447b40e7,0x7b80f7b7b80f7b7b,0x7b5b7b5b5b7bdb7b,0xb80f50f1c1c80f5b,0xf5b1c1c50f5b5b7,0x3047bdc7b7b1c5b5,0x76b4b6b226c446b3,0xe13b203300e6b0e,0x6b006b06b122120,0x7b7b6c7b01c3b4e,0x6b3304003b007b3b,0x3306b7786b221c44,0x6b06b12202116b0,0x51df01c3e06b006b,0xc007b00e7b1c7b0d,0xd6cf60d2b60e01c1,0x662667d8b662b2b7,0x7cf8b9662b8b2b8b,0xb0e98b9598b2b0e9,0x6b8b98b96b790df2,0xf62b66202f6b8b8b,0x6c60d2b1e62b7dd9,0xb962667d8b662b7d,0xb0e98b9662b8b2b8,0x8b96b2b98b9598b2,0x24f3f6b8b8b6b8b9,0x6cf0e62b661b2b66,0x8b2b8b9021e67d8b,0xdf2b0e98b966992b,0x7cf8b1e98b96b790,0xf6b8b8b6b8b592b9,0xf5995d081df004a8,0x1df10782002499a9,0x1df56bb9f56b9d18,0x8e7f85d66c5f9d46,0xf038f902e1df548f,0x71df2b5a9f50dd1d,0x7f6af59595d2b5d5,0xb5566552b52b6e53,0xa68b3a0df23ba7b9,0xb52f7d2b8b6661df,0x861df568b52f105b,0xdf648f38f7d2b8b6,0x8b1023b3b278271,0xdd8bdddd9d9a1df0,0xa6071dfa9d6a61df,0x7706f7889d522055,0xae1df0271df156b8,0x9faa1df003af1150,0xb9dcb9d671dfcb5b,0xc61df2e5dddd2e56,0xb0e59d55d55b61df,0xba55171dff8f1e5c,0x74b4b2b1b771b2b2,0xb876b6b7994b778b,0x92b90e2b8b8b88bb,0x4e8be1f8b41f8b2b,0xf571df8b8bfcfecf,0xb6464241f671df7b,0x2467d8b666c661b2,0x662b8b2b8b944694,0x2b98b9592b98b0e9,0x6b8b8b6b8b98b96b,0x35af849f85d5623f,0x2b0e50e3871df90e,0xe547f381df59592b,0xb9ba5566552b52b6,0x57d2b8ba68b23ba7,0x2b8b568b1355b52f,0x8258f65af871df7d,0x2df338b1323b3b27,0x1dfa9ddd8bddddd0,0xd02202254452a6b7,0x156b877121df7889,0xdf334af1150e358f,0xdd2e56bcbcb55e02,0x5cb0e59d55d3e5dd,0x2b9a55c71dfd5f1e,0x2b1b771b798b1b1b,0x6b7994b778b74b4b,0x92b0e8b85b5b876b,0xb63f8b41f8b2b92b,0xf8b8b68fe71df4e8,0x41f181df32f081d,0x622a8b2a6b1e8b3b,0x8b0ea8ba8b5ea226,0x8baa6afa668b2b2b,0x6b1e8b0075f8badd,0x8b5ea226622a8b2a,0x668b2b2b8b0ea8ba,0xf8badd8baa381dfa,0x13358b88b88b0085,0xb58b5e511661158b,0x668b552b2b8b0e58,0xb88b008b5dd8b0e5,0x1661158b13358b88,0x2b8b0e58b58b5e51,0x5dd8b0e5668b552b,0xb6b62262063b668b,0xb262266b776b74b4,0xb0e6b63b100123b3,0x2b1e6553b3b662b2,0x62262264462550e6,0x2266b776b74b4b6b,0xb6b66133123b3b26,0xe62b1e650e3b663,0x774b1b771b8b853b,0xf1df6b87fc82b84b,0x9890e88b997786bd,0x888b88b8bfc8b2e8,0xb1b771b7981b1b89,0xb6b87fc82b84b774,0xe89891e8997786b7,0x66888b88b8bfc8b2,0xb74b4b2b62262060,0x123b3b261164b778,0xa660e2b8b2b60100,0x565668b62b1e600a,0x4b2b622622633625,0x261164b778b74b,0x61e06602b6613312,0xb24e060668b62b1e,0xb668b6b774bab226,0x122126b0e16b26,0x6b3b6b6b8b8b0e6b,0x8b7d2e8b6b8b003b,0x2e0980df6b8b8b6b,0x53af6b7786b226b2,0xe6b006b6b12216b5,0x6b06b006beaf9b0,0x6b6bc81df6b0e60f,0x8b9b9bdbf9b80f9b,0xb980df87fd81df6b,0x74b0220226b33026,0xe13b26b448b6b7,0xe06b006b06b12212,0xb07b7b8b7b08b3b4,0x20226b33020e07b3,0x216b444af6b77802,0xe06b006b06b06b12,0x7b80f7b060f060f3,0xb8cf0097f007b00e,0x59770df109770dfb,0xf991df58bb9cf6b6,0xf74f581b6c98b5b4,0x6be9f56b5598b5b4,0x6b156b886b0e76b,0xb6b006b1150be1df,0x6b0e5f4fcb0e6b56,0x591df6b0e56b6b55,0x66a0e5cb1e590f55,0xdf692b2b0e9f9f69,0x92b0e9c9f6959291,0x9552e62b1e695a96,0xd94b2b9e41df0c0e,0x90c9ac9bb9796b97,0xdf96b992b92b2b0e,0x6b0d2e0c6b0c9891,0x92b2b9acf0c0e90d,0x90c989bb9796b98b,0x91df96b992b92b2b,0x6b0d0d1e0c6b0c99,0x2b0d662b1b6c620d,0x56c558b2d1b8bcd9,0xc92b7d4b051df1b,0xb659139770df5b0c,0x1342d5b5695485b6,0xe76b6b56b556b659,0x150e36b156b886b0,0x1e5cb6b556b336b1,0x5cb1e590f1e56b6b,0x692b2b0e96966a0e,0xb9c9f696644391df,0x52e62b1e695a9662,0xb97d94b2b90c0e95,0xb2b90c9ac95b9796,0xe0c6b0c974f96b92,0xb2b90c0e90d6b0d2,0xc9895b9796b98b92,0xc974f96b92b2b90,0x6b0d6b0d0d1e0c6b,0xbaa22a6b8b0e6ba,0x666b2b6b1ea8b3ea,0xe6ba6b27f6ba6b99,0x1ea8b6ea22a6b8b0,0xf6ba6b99666b2b6b,0x4f891df85941df95,0xe58b5e5113358b8b,0x96b6b55662b2b8b1,0x358b8b4f74f856c9,0xb2b8b1e58b5e5113,0xf1911996b6b55662,0x92e64b4b99779926,0xdf899191e1293b26,0x61df692e68899b91,0x91e10e685e1a9a93,0x4668899680df8991,0x5e109a0771df690e,0xa91e68989341df19,0x99191e10e685e1a9,0x2690e3664b4b9977,0x8989193e1331293b,0xe10e685e1a9a91e6,0xa91df84b91341df0,0x9a9361df2e64b889,0xe11ea3e68606fe1a,0x77003b109e11e61,0x112200256604b4b0,0x59598995b8990102,0x110e582e13313003,0x4b4b9977993b6966,0x9691001293b26226,0x1e69593b662b2b0e,0x977996966552e62b,0x31293b262264b4b9,0x693b93b663b96613,0x10110153b2e62b1e,0xf81df8b0e18b80e,0x10e583e100880e91,0xf8b0e18b80e10110,0x3e100880e910191d,0x3dac94cf80e90e58,0x9ef1df6b99fc92b9,0x6b89989898989779,0x10186bacacfcac88,0x11091df00e18b82e,0x980e90e585e10e09,0x7b6b99fc92b93dac,0xb899898989897799,0x6686bacacfcac886,0x1164b4b997799060,0xb0e9601001293b26,0xe62b1e6009a662b2,0xb4b9977996066550,0x9661331200261164,0xe00e62b1e61e0660,0xdf6694b4b9977994,0x1221290e192681,0x993b9984f9b0e9,0xdf9bbc9bbcbc6bbc,0x4f6b6b64fbc6be50,0xb886b0e76b6b2e06,0x6b6b1221781df556,0xb006b78f9b0e6b00,0xd91df6b0ebc6b006,0xb9b33f9bbc9b6b6b,0x1df09ff91dfbc6b9,0x11287006b64f6be9,0x3b0bc7b9b9b6b902,0xe09b9b64f03b3bbc,0xaf88bc0e74a1df82,0xb9b01221881df557,0xbbc6bd91dfbc6b09,0x3f8a1df78f78f9b9,0xb7a1df7b5a1df007,0x4f0bcebf0a1dfbc7,0xbc0bc6a0df0ebc06,0xb9b69f9bbc9b93f0,0x1df8700a7f3a1df9,0xcbc7b9b9b6b6b0e8,0x977990e0964f1e0b,0x192981df4494b4b9,0xe09009091221200e,0x3b7b7bbc7b0bc3b4,0x76b6b0e06b003b00,0x1a81df446b886b0e,0x6b006b06b06b122,0xe7bbc7b0bc0bc3e,0xe06a1df44f07b00,0x6b6b5b86b6b01011,0x1221133130031e58,0x206650e070e06b,0xe1010e581e121122,0x1e8b02df88b818b1,0x8b4b1222e11ea1e6,0x3b3b21e64b4b80e7,0x71b2e7110e685e12,0xc2f8b2d1e71e2b1b,0xb1e72b74b4b1e78b,0xf1e71b2b1b2b1b71,0xdf1e71bc6f1b590d,0x73e2b1b71b2e7ba1,0xe78b15f8b590df1e,0x2b1e74b0e2b4b2b1,0x771e2b02fe71e2b7,0xf270df150e7ca1df,0xd452169cf108b5b4,0x24256b1096c54402,0x4452dcb0e6b00245,0xbe9f56b22551e06b,0xce1df06b1008776,0xdf6b0e56b006b115,0xe5cb1e590f55da1,0xb9692b0e9694646a,0x9692b9f9f6966950,0x970e9552e62b1e65,0x6b992b92b1b91b1e,0xf0c99770e9270df9,0x9796b91b91b979ac,0xc1b0c0c6b0c89bb,0x112120e10d6b1b1b,0x8899680df8991012,0x9a0771df690e466,0x4b97926f190e23e1,0x10e685e1293b21e6,0x899103211212330e,0x331300354498995b,0x3b03b03b100e20e1,0x1e1211220023b660,0x9602462426110e58,0x2660093b442b2b0e,0x62263b93b93b690e,0xe62b1e61001293b2,0x3880e910303153b2,0xc51df00e10103e13,0x1b1e970e90e581e1,0x4cf899771e9891b9,0xf6b99fc92b91b979,0x886b81b97799ff1d,0x6232686b1b1bfc1b,0x300442b2b0e96023,0x11609090600e2663,0xe62b1e6100120026,0xb0e9002302329000,0xe209330e099db7,0xe102066909090e,0xbbc7b0bc3b012212,0x2326b003b003b7b7,0x36bdb7b0e6b00230,0x6b0e02206b6b3303,0xbc0012210506b070,0xbbc7b00ea1df0bc0,0xfa1dfe5f07b000e7,0xb2b0e924242660e0,0x262626959a90e462,0x9a9a91e62b92b926,0xe4622550e62b595,0xe65522442b76b770,0x1e21e63b73b70602,0x3232110e673b53b5,0x19330e0953d80e92,0xe090909092029212,0xc80ebbd100bd0012,0xdf800e3611001c81,0xe63300442b82b2b1,0x11e01e602b080602,0xf001e661f6866100,0x76b7700e3022009a,0x23b23b3b23b2554c,0x7070e06b0e06b33,0x8c208c200e20506b,0xe213b24c710010e2,0xb20723b3b2774c70,0xe210e2022a023b3,0x786b0302c3b1df6b,0xe56b4c84c876b1df,0xdf6b130301461df1,0x131df6b0d1df0d91,0xf6b800e7086b2cf0,0x11851df00e50da1d,0xdf781125f03d1df0,0xbf550b1df4c877b1,0x78554c880e207c1f,0x1df0114c004c116f,0x6b00e3022f5f105b,0x303306b33554c80e,0x706b0e06b006b6b3,0xa1df0010010506b0,0x7bbcf008c008c00e,0x7b7b84c80e27c4c,0x5004b1df54f07008,0x3b99624294f7b0e2,0x7b94f74b9962623b,0x60e3ba8ba242671f,0x41612d5b8b8ca262,0x4b99616100971df4,0xaf95961411d5b1d7,0x1d74b09096161005,0xd995b5b990e09f7f,0x33030035af9591d5,0xe090909090e091e0,0x21df4b1d4b01d6b7,0xb51416290df5b002,0xb98b92d5b1616008,0x909003b3b71df48,0xdb6b2d5b0219c8ca,0x6a1dfc71df44af6b,0xf8cfa1df06b06b03,0xb6b10110129c4b1d,0xb6446886b6b7b86,0x3b102e13310b3b3b,0x11e3b1e63b6b3b6b,0x6b6b1011220e685e,0xb005445886b6b7b8,0x6b3b6b3b104e13b3,0x1002e12e3b53b53b,0x99101122810e581e,0x3b9544988997b8,0x3b93b93b93b105e1,0xe585e13b93b93b9,0x988997b899101122,0x102e13310300544,0xe585e12e09090909,0x6b7b86b6b1011220,0x13311e3b5445886b,0xb53b6b3b6b3b101e,0x581e13b2e12e3b53,0x1df800112215810e,0x5445cb8cb0e5bdb,0xb080e01100330033,0x5009af056e05050b,0x855f0f58005b1df0,0x96066220011004c0,0x364462b2b995b2b9,0x9090601e64334300,0x2e64b1e65e01e60,0x2b4b0c4b0c71b770,0x42df2b8b0c4b2b4b,0x1e768fe71df8b2bd,0x1b71b1e7fc5b5bfc,0x2b0e1b0c1b2b1b0c,0x1b83f1bfc1e70e1b,0xf03fab1df7e739f7,0x1dffc898b9879b1d,0x9876b1b91b9ad808,0x1b91b9e4f2b8b92b,0xcb1dfab1df72b1df,0xb876b76b77db1df7,0x6b5b6b181df6bfc6,0x1e77b76b0e71e6b8,0xb86b7b6b7b6b7b6b,0xe76b1df6b0e71e6,0xb7fdb1df1e79b1df,0x1df2b2b926626677,0x9561df2e60e2b92c,0xa3e62bee65959a9a,0x793e23e55e61e51e,0x22dcf9a97c0f790e,0x1e0201e29e00e28c,0xe00e27222e7c0f77,0xe20221e028c1e21,0x1e21e672b3e702e6,0x3e672e65e21e61e5,0x11e21e61e21e51e2,0x89bc1dfbb8920021,0x96b0961df95983d,0xbbb8b81df10aaf01,0xc106b6b01c55eb8e,0xfbb8553d881bd00c,0x6b50100106b6b008,0x4f08c1df0110010,0x2bec1df2b8802e61,0x610010aa01e682b8,0xf68611e611e6113e,0x1e610010aa02e661,0x50dc1df5a0111e61,0x4c3e70e0ab9b6b51,0x28c0e2a61df556b7,0x1df4c2e71001228c,0x5e2127c0e29b55eb,0x27270e20e7554c77,0x228c250e21700712,0xf12e27c1e2a10a01,0x882cf8cfc1dfd91d,0x591df84c876d1df7,0x72f2d1df1b61df55,0xb1df4c878d1df781,0x880e27c7c10cf55f,0x4c874c118f78554c,0xb6b8bf154d1df511,0x77d1df786b0e08c9,0x1c61df556b84c8,0x6b8c08c0d91df6b1,0x4c879d1df78c81df,0x3e207c19b550c1df,0x9b128f78554c88,0x1df017780708819b,0x501d1df8c9bf105d,0x4fdc9b001e2558c0,0xe0aa02a2062629b9,0xaa94fa9b0e04b71,0x3b3b1e0100120029,0x9962629b94f41f9b,0xb74b94f4b3ea2a20,0x99aa94fa9b741f74,0xdf3b3b100123b3b2,0xf0d9b3b3ba8caad1,0x2a8ca8ba26269b71,0x1fa8b74b74b1ea2a,0x1293b23b3b8b0ea7,0xb00a8c4da3b3b100,0xa8ba26261b71f1b1,0xb71b71b3ea2a2a8c,0x93b2001b0ea71fa1,0xafa8c003b3b10012,0x381dfa5f13b123b6,0x1df2d00c8f10123b,0xe61df561612d1d7f,0x4b74beb4b3e52525,0x3b200551d55d7eb7,0x55006b5100123b,0x961615d1d8f1df5d,0x1d4b5e5252548f95,0xd55d7321df74b74b,0x3b200f21df5bb551,0x500506b50100123b,0x99f1dfbb5d90e00e,0x96b048f9595d1d5d,0x1d51d5bb55d50090,0xd001d501d6b51d05,0xbb4b5dbb1d4b5d51,0x500506b6b0421df,0x3e1df00500506b6b,0xfaf1df90f0e014f0,0x258b5161690f290d,0x1e58b74b74b1e525,0x100123b3b2008b,0xdf1b1b1e068b10e5,0x25258b516161b290,0x1b1e51b71b71b3e5,0x5500100123b3b200,0xb98b99b9c20f9b00,0xe525258ca071df58,0xba559c59b74b74b1,0x2a1250e152009b5c,0xe50a0553b3b5150e,0x6b9b9cbf1df9b000,0x171df53af6b8e1df,0x8c0e525258ce91df,0x9c59b7878551d1df,0xe1df100cbcb9b0e5,0x5e1df00e51150e24,0x888b818ba5500550,0x12120e18b30f1155,0x658174b74b0e581e,0xb9b003e123b3b260,0x481df691df9b0bfb,0xaf8c0121209308c3,0xb9b0bf9b202daf0d,0xf8c07004b09b0bbb,0xc006060e1df0bd1d,0xdc9b2e0202002008,0x8c3581df8af9b0bf,0xf0daf8c012120930,0xdcdc9b0bf9b202da,0xd1df8c07004b09b0,0x8c006061e1df0c,0x52f1b1b2e0202002,0xdf0505506161501b,0x5552f51b202024c1,0x1505707004b01b50,0xe0202009e1df0010,0x616150bb52fbbbb2,0x202024c1df050550,0x4b04b505552f58b,0xf0500dd1df057070,0xae1df0e01012e1d,0x770dfbbbb2e02020,0x20250550161609bb,0x15057004b01e5bb,0x2e020200be1df001,0x61609bb770dfbbbb,0xb01e5bb202505501,0x1df00101ab057004,0x6b13b10e020200ce,0xa1e60e86bcf1df88,0xa3e68606fe1a3b3b,0x123e11e61e1a3b3b,0x1e51b83e1b10112,0xe13c1df0be103b3b,0x1e103b3b03e51b58,0x12123e103b3b011b,0x86bdf1df886b13b1,0xbe16b3b3b6b1e50e,0x83e5858e13c1df8c,0x53b3b5181e183b3b,0xdf88913b112123e1,0xb93b959590e89ef1,0x3b3b83e58506fe16,0x2123e153b3b51e18,0xe89ff1df8891011,0x8506fe16b0095959,0xe150051e180083e5,0x2df886b13b112123,0x3b3b6b1e50e86b00,0x83e5858e18cbe16b,0x53b3b5181e183b3b,0x8bb81012122e1511,0x120e1000e1011558,0x10e58112d1df012,0x201015005107008,0xe101155887b81020,0x3d1df012120e1000,0x5107008010e5811,0xb880e02002010150,0x2e58cb8bb102dfb,0x15d81df00f91df50,0x1dc1df0e5151515,0x14d1df5d1df0e515,0xc583e5f0f5855150,0xf50e1bb0080e5004,0x620e02055005e1d,0xe2b9202df2b2b96,0xfe65009309a303e6,0x650050aa03e64b03,0xc0c71b70505007e,0xf1df2b0c4b2b2b4b,0xdffc1e7fcfecf2b3,0xe7bbf1e7fcf1f0f1,0x7fc65f1f1dffc08f,0xc3ffc4f1df2bfc3e,0xe8ad0e72f1df772b,0x878571dffc898b90,0xacacfcac7ac72e87,0xb002df6b87bb8ac8,0xe2b8b2e82b887786,0xf70df2b8b2b92b90,0x1e2b71b71b2b2b8b,0xb4b2b2b3f1df2b8b,0x2bfc9972b74b74b2,0xb87b8f6b2b6b772b,0xdf888b8bfcfc8bb2,0xb0e89895b5b8b991,0xf1df8b71b71b1e8,0xbaf1df74b74b1e8b,0x96b76b7bbbb2b8b2,0x2b8b92b9882be4f9,0xbb72b72b7ec1df3e,0xf2bbb2b2b4f1df2b,0x2b82b72b72b76f1d,0xbbbb102dfbbbb0e8,0x8777b72bbb6b76b7,0xbb6b671df6bfc6b7,0xf7d1dfde71e6b86b,0x8ce72f1df4e76d1d,0x1dfc7f8bb102dfbb,0x3226b0e7fc6b6bbf,0xdf446b8776b00230,0xb0220206b1221061,0x60f3e06b006b1e06,0xf7b00302df060f0,0x711df007b00e7b8,0xe15e31e53e1b0e30,0x51b51e310e313e35,0x1b10100fe312e33e,0xe103b3b01e61b83e,0x3e61b6de16111b5,0xe67e11e61e103b3b,0x4b4b2b74f4b00e20,0x662b2b01e68b0e26,0x66ed62b661b655aa,0xe77b8002404220e5,0x33031155225889d0,0xe05007b1e0503301,0x902df0500e57b51,0x21005000e59d57b0,0xe78b4b122123e12,0x123b3b263364b4b8,0xea1e61e81eb3e133,0xf84b85e10e685e11,0x11ea1e64b0e8c02d,0x61e11ea3e68606fe,0xe2b4b2b7e77e11e,0xb3e71e2b72b1e74b,0xb1e71e1b2b1b1b71,0x2d771e2b02fe71e1,0x2dfdb904334000e7,0xdb6b01c431e03b01,0xdf229090ec0112df,0xe192004b979651,0xe0900909190e2012,0x7b7bec7b0ec3b2,0x776b751df226b06b,0xb06b116b0e201008,0xdf0ec1e06b006b06,0xec000e7bec7b0f02,0xf603ba6ca220600,0xa22a0b0b3b62b1b1,0xaa13310087785225,0x5500b0b0cafcaf55,0x2f05050b0b0a0500,0x356c512460e0b0d8,0xdf048b42b1b35f64,0x2151df26c99b9212,0xf10f6b901323b3b,0x55a03b3b4462b1b1,0xf0e2555cf9b9b7af,0xf1008778251df531,0xdf1153242df3312d,0xda1df56b231df712,0xdf00550550cbcb55,0x5c60df0a05f4f412,0xcb1e590fa3f0501e,0x130af21c6b9b6b55,0xb6b0d51df33f02df,0xa1e042d7b10f10f6,0x30e0432341c99544,0x6b044001e4090943,0x250544eb2beb2b04,0x220133100877852,0xb052e050e00d05,0x8522500b1e00e50d,0x3301150e30100877,0x5052e00b0e0cb050,0x4000b0050e0b90f0,0x1c6b5b6b1c556b4,0xe406b06b033010e4,0x12df0212df004400,0x440cb0e4390df03,0x3b00511008855330,0x8b00512df05053e0,0x22662006602b01e5,0x2009b9b70fa70faa,0xc3e0442b0902070f,0xc0e0a10f0a000ead,0xb0ba00a00dc0ead,0x1b1b1afa6caa0ba,0x1b690df1b1b00220,0x1ba00910f3ba442b,0xdfdba10f3ba3b0ea,0xa10f1b1ea1baa612,0xb000ea22008b8b0e,0xeadbdbadbdbadbd,0x8b1ea8baa612dfdb,0x5511661dba442b2b,0x151c13300881c51c,0x1c053b3b442b2b00,0xf05056b3e5380df0,0x56c0e5443e590fe2,0x1133001b1b551df,0xb4452b1bb4f1b1b0,0xe51b5086f053b3b8,0x98f050505512df00,0xb70f8af551b1e51b,0xb0440930db3009b9,0xedcdbdc0db0dbd,0x440dbdb002b0dc,0x33001b1b555e010f,0xb050550116611501,0xe0440e02b01b0e51,0x44011330088554,0x402b01e58b0ab055,0x226b46b0e3043e04,0x6b0e301008776b1c,0x6b0e06b06b033011,0x1c7b0812df01c4e0,0x3c1e01c007b00e7b,0xb774b022bc12213c,0x2eb0e14d24d44ec4,0xdbdb9b9b4dbcec4d,0x4decec00eb3c3ceb,0x4dec9bec9b4dbcec,0xbc12213c3c4decad,0xeb4d44ec87784d22,0xdb9b9b4dbcec4deb,0x9b3c3ceb3c3cebdb,0xbc4d0eecbc9becec,0xecad4dec9bec9b4d,0xdf4e70df206694d,0x506bbcec3b3901e7,0x6b0e70df4e70df20,0x133bcec3b12dfec3,0x4ec0704b022bc122,0xb0bcec0200e10204,0x4decec331e0db009,0x4dec9bec9b4d00,0x708022bc1221334d,0x9b0bcec1e044ec0,0xbecec9b330330db0,0xbec9b0bc00eecbc9,0xe20bc330ecad0ec9,0x7080e00e20bc000,0x9b001221050f02df,0xf007b00ea1dfbc00,0xfbc5b7b5b7b1e378,0x7b7b303bc1cfb12d,0xc7b0303bc8b0dfbc,0xbc5b5b19f000e7bb,0x7bec4bbc7b4b7b66,0x7b0e47b0b0e7b0e4,0xbc7b7bbc40b0b40b,0xbc5b5b2e7bdb7b7b,0x7b5b5bbcec7bbcec,0xb7b50f5bececbcbc,0xb55bc5b5bec7b0e5,0x7b0e47bec8bc7b87,0x7bbc7b7b40b0b40e,0x5b5b7bdb7b7bbc7b,0xbcececbc7b5b5b7b,0xbc7becbc5b5b7bbc,0xf7becec5b50f5bec,0xdf337bec7b7bd12d,0x44000e4007b06a1,0xdb1e07b0fa1df33,0xec67fb12df33db0,0xe7bd12dfec7b5b5b,0xec3030ec30303300,0x50e07b052542024,0xe30100877852252e,0x501e57b03301150,0xcda2a0052e01e57b,0xfa8ba71f0d8b76c4,0xaf1b8b122df11f11,0xaa262671f6ca8b2c,0xe70d4ba6ccda9b9b,0x293b2a8b4b4b71f0,0xea71fa8b1ea1331,0xebad556161a11f8b,0xb3b25eb4b774b5eb,0x3e51c0e5ad133123,0xb6c4cd512e51d5ad,0xdf58b5290df74f81,0x58b22d1bad0df222,0x56ccd90f5516166c,0xb4b290df0e774f4b,0xe5133123b3b258b4,0x4eb1df558b1e58b1,0x59c20f12211287db,0xa9b45f11f1e59b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=[[w4,w31,w7,w1,w2,w0,w3],[w4,w31,w7,w1,w2,w0,w3,w8],[w4,w31,w1,w2,w22,w0,w5,w3],[w4,w31,w1,w2,w22,w0,w3,w8],[w4,w31,w1,w2,w0,w5,w3],[w4,w31,w1,w2,w0,w3,w8],[w4,w33,w65,w2,w0,w5,w3],[w4,w33,w77,w2,w0,w3],[w4,w33,w44,w2,w0,w5,w3],[w4,w33,w1,w2,w95,w5,w3],[w4,w33,w1,w2,w96,w5,w3],[w4,w33,w1,w2,w0,w5,w3,w66],[w4,w43,w1,w2,w0,w8],[w4,w224,w1,w2,w0,w5,w3],[w4,w49,w44,w2,w0,w3],[w4,w49,w1,w2,w47,w0,w3],[w4,w49,w1,w2,w96,w0,w3],[w4,w226,w1,w2,w0,w3],[w4,w329,w65,w1,w2,w0,w5,w3],[w4,w127,w1,w2,w0,w3],[w4,w65,w25,w2,w0,w5],[w4,w65,w25,w2,w0,w5,w3],[w4,w65,w1,w2,w30,w0,w5,w3],[w4,w128,w1,w2,w0,w3],[w4,w25,w1,w335,w2,w0,w5],[w4,w25,w1,w2,w150,w0,w5],[w4,w25,w1,w2,w95,w0,w5],[w4,w25,w1,w2,w0,w5,w66],[w4,w330,w1,w2,w0,w5,w3],[w4,w331,w1,w2,w0,w5,w3],[w4,w77,w1,w2,w0,w3,w38],[w4,w92,w1,w2,w0,w5,w3],[w4,w36,w1,w2,w0,w3,w8],[w4,w173,w1,w2,w0,w5,w3],[w4,w173,w2,w0,w5,w3],[w4,w129,w1,w2,w0,w5,w3],[w4,w44,w1,w2,w0,w3,w8],[w4,w45,w1,w2,w0,w8],[w4,w7,w1,w94,w2,w0,w3],[w4,w7,w1,w2,w22,w0,w3],[w4,w7,w1,w2,w0,w3,w38],[w4,w7,w1,w2,w0,w18],[w4,w7,w1,w2,w0,w18,w8],[w4,w7,w1,w27,w0,w3],[w4,w7,w1,w27,w0,w3,w8],[w4,w1,w339,w2,w0,w3],[w4,w1,w341,w2,w0,w3],[w4,w1,w23,w150,w5,w3],[w4,w1,w23,w95,w5,w3],[w4,w1,w23,w47,w5,w3],[w4,w1,w23,w22,w5,w3],[w4,w1,w23,w22,w3,w8],[w4,w1,w23,w0,w5,w3,w66],[w4,w1,w23,w5,w3,w86],[w4,w1,w23,w18,w8],[w4,w1,w343,w0,w5,w3],[w4,w1,w2,w30,w0,w5,w66],[w4,w1,w2,w242,w0,w5,w3],[w4,w1,w2,w177,w0,w5,w3],[w4,w1,w2,w244,w0,w5,w3],[w4,w1,w2,w34,w0,w5,w3],[w4,w1,w2,w34,w5,w3],[w4,w1,w2,w132,w0,w5,w3],[w4,w1,w2,w358,w0,w3,w185],[w4,w1,w2,w22,w0,w114,w8],[w4,w1,w2,w22,w18,w8],[w4,w1,w2,w0,w50,w8],[w4,w1,w2,w0,w245,w5,w3],[w4,w1,w2,w0,w246,w5,w3],[w4,w1,w2,w0,w247,w3],[w4,w1,w2,w0,w86,w8],[w4,w1,w2,w0,w61,w8],[w4,w1,w2,w0,w252,w8],[w4,w1,w14,w0,w56,w5,w3],[w70,w1,w2,w0,w5,w249,w3],[w70,w1,w2,w0,w5,w3,w152]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 405) (nx := stop_x_6) (decHints stop_P 3593 [0xf0a1df0731df07af,0xb55fb1df50b1df79,0x2df824f577f559b9,0x2df159b889c0e742,0xdfcb511f1150e232,0x559b0e59ccb9c522,0x59c59bf6f4e59c5a,0x87db40c1df559b0e,0xfa59b59ca22df512,0x9b22d5ba9b11f51b,0x5ba5a559cdb54334,0x2df9cdb55439b22d,0xb550909622df5582,0x720f4b5db11fa9b9,0xe15259b4b4b9c0e,0x9b4e59c150e2a125,0x6b3e59b5cba559c5,0xfb12df9b9b5506b0,0x9c0e7922df85db11,0x150e2722df159b88,0xe59c59b4e59c551,0x20a00aa2e5cbcb9b,0xe2774040422aa772,0xe4a4b721f77aeb1,0xe71e21e57277a78b,0x21e53e215511e0b3,0xb70bde21353510e,0xb0b115512e0bb0f,0xd30f558815050051,0x111b540e341cd15c,0x54b4ba0f74f4b1e3,0xe5a0f5896f58b0e4,0xd0b9b9baa00558b0,0xb0b20202a8b0b0bc,0xa0b26c2a2acaf000,0xb11f8b0b4b4b0e,0x323258b442d2d550,0x545526c25252d332,0x3b308af448b44b4b,0xbf2dbdb633db3db,0x3cf9e1211f4b22df,0xf56fc12df1e43e81,0xe135e181e1ccf56,0xe145e183e1f22df,0x4842e1032df132df,0x921212111e41e83e,0xb30f5588111c1df1,0x254454b774b1911e,0xe15118133123b3b,0xd03e3110e581e16b,0x512df2e0800e108,0xf80e5b80afe3031e,0xe38d38b55222dfa0,0x5b35b5b855a0f881,0x5300616105b055e3,0x30e525252e323233,0x5b75b74b74b30f4b,0x61605b055e3551d5,0x250e3232333b3001,0xe55b74b74b30e525,0x13c1df1011e06e31,0x17e0102e15e0802e,0x13e585be18112121,0xc23b8b70303e101e,0x1a1df9beb3c1018a,0x5058080883e109b0,0xe8432df88102e10,0x3e585ce1212111e5,0x70770eb0eb3e25e1,0xe2bd0a0612df1c70,0xe7030bd8beb22bd2,0x1e28baa122df21f2,0xdbaaeb21f2e7200f,0x2e721f770e200f22,0x220db07004e271e2,0x3c221f700e32e020,0xebeb1e7eb33030eb,0x77277db72e23cdb,0x1e200f022a00eb70,0x2eb3130f8b185b01,0x9b3bc91df23beb3c,0x3b583b83b883e13b,0x532df8813b2e13b5,0xe1811212111e50e8,0xe181e13e5854e155,0xb12120daf000e150,0xdbdb9b03c4e0db09,0xb0000f00edb0bf9b,0xe070e04bdb0232d,0xbdb9b221e02044db,0x4209b0adb00dbdb9,0xdb01db1dbdb1e042,0xe04b70e0a02a200,0x2002a0aa94fa9b,0xdba0024249b9baa,0xdbdbadb1db1dbdb0,0x8b74b74b1ea2a2aa,0xa2aa2008b0ea71fa,0x3030db05b0daf00a,0xf5bdb5b5b3312323,0x39b333b33cdbdb0b,0xe5bdb5b232db3c3,0x32433db3c37334b3,0x5b0b1f212132323,0xb774b330330330db,0xb220e33c2db44eb4,0xb1e3eb3c320e322e,0x300f335b35b5bdb5,0xdb05b1e0daf12123,0xe75b4b0e3033030,0x33c2db44db4b4bdb,0x5b5b20e322db220e,0xb1e3db33c0e3dbdb,0xdb3c335b30e5bdb5,0x508110db3300f0e3,0xdb0e310e31331310,0xe5823211e3115232,0x330b335317338310,0x5b004c1df506161,0x3251154b774b3303,0x330e55b20e322523,0x535552f55b1e3535,0x2121133632df0e35,0x30508118c1df1021,0x221544587782e313,0x1e315118233220e3,0x543313310e580e31,0xb2e0cc1df5020242,0x3252254b774b3305,0xe55b55b20e322523,0xe55b3e353351e32,0xb5e35e05b2e05033,0x5b5b5e31c551c1e5,0x61604fe30e5b551c,0xe75b4b0e3005b051,0x3251154b4b770df0,0xb1e355320e322523,0x33732df0e3531e55,0x105080101e121212,0x54450e80e75b84e3,0x11581233220e3221,0xe5833832df311e3,0xf59af50505331331,0x805b08850511dc1d,0x41e5850e303301e4,0x51cb52533250e10e,0xf350e35510e41451,0xb3382e4f0f4841d1,0x1df9b0e09b043345,0xe0712df07b1e00d,0x9b8b7b9b7b7b09b,0x7b7b202322c02c0e,0xdf07081e09b31f9b,0x207f303220050c32,0x1df29f000e7b9b7b,0x1df54b1df531df6a,0x7f0f02df9b9b551d,0xdcb9c742dfcb3305,0xa359b44524524252,0x5224fdb5252559c3,0xc59b7878f2f3530e,0xe2d32df1339b0e59,0x1df53e32df351150,0x508113d1df1008a,0x20e3185b0e310e31,0xdf311e3151189b23,0x38310e5823232832,0x3a1df3353351373,0x4d1df55b1df5089f,0x505805b08850511,0xb842df5b80e30330,0x1cb5523322e5cb85,0x350e35510e515515,0x83e5f0f5851f60df,0xf52e00e10e5334c5,0xb833033008005d1d,0x32325445cb8cb1e5,0x817e31e55b313232,0xb338339b3855f0f5,0x353533e32df35315,0xa1df5a1df220e322,0x7b1df77b99f9b7b7,0x7b412df8e78d1df7,0x8775b785b5b87bfd,0xfe79bfd9b522df7,0xe755f5b4e7c80df0,0xb88e7542df342df0,0x2e7babf85b842df5,0xb5b5b7b1e79d1df7,0xfd9ba22df87875b7,0xb5b0e7c80dfae79b,0xf442df775b5b1e75,0x42dfd7f5b5e7642d,0x333e10e7fd5b5b7,0x1133ee13315e080e,0x113e5851232315e0,0x8033004e13311033,0x5e01133ee13315e0,0x113313e585123231,0x9bdc7baa94fdc133,0x40b0b40b0b7bdc7b,0xba9b7bdc7bdc1e0b,0xe0ba94fdcadcdca9,0xf40fa94fdb0bd0f1,0xb0b77b7b7dc9ba50,0xb9b40f9b0e0bd0f0,0xc5bdcdc40e0b40bd,0xe0bd0f0b0bdc5bd,0xb7e0b3e1baa71f1b,0x71fa8ba8b1e1b0b1,0xf1e0ba71f6ca71f,0xa71f40fa71fdb0bd,0x8b1e0b71b1b71b1b,0xb40e0b40bdb8b40f,0xf0b0b6c5bdb5b6cd,0x1d1c551d1d0e0bd0,0xf1c5b3e41c1d1c2d,0xd1c55d52d1e45b40,0x40f51d5b51d30f51,0xb730f1c41d1e451d,0xd445b2d40f5b75b5,0xb5b1c40f0b5b0e41,0x9b9c7b559c9c9e40,0xb1b7b012df7b9c7b,0xe40bd0f1e0b1b7bd,0x9cdb59c9c59b59b1,0xb49c1e40b9c1e0b5,0xb9c0b0b75b5b7db9,0x40b40bae49c440e0,0x7b9b9c7b559c9c7e,0xbdb7b7b112df7b9c,0xb5bd12df7b1e47b7,0x9c9c59b59b7bd0f5,0x9c9b49c1e459cdb5,0x5b5b5cdb9b59c5b5,0x5b9c5b9b0e49c447,0xe45c4b42df449c9b,0x7bdb9b9bdc0bf0b6,0xdc5b5bdc5bdcdc7b,0xb5bdb0bf40b40b5b,0xb5b5b65b6db5bdbd,0xbdb4b5b4b5b9b5bd,0x4db1e5bdb5bdb0e5,0xbd0f5b5b40e5b45b,0x5b1b45b45b1b45b5,0xb447e1b5552f1b5b,0xb55b5b58b58b6e41,0x52f5b45b1e4540f5,0xe45b441e5b55b5b5,0x2df45b4452f2e5b0,0xb0b5b5b0b5b1e4c4,0x50f55f0ff0f1b445,0xf1e48f0f50f8f0f,0xf0f4585850f5b5b5,0x5f0f5b5f0ff0f1e4,0x45c4f0f85b84f0f4,0xb0e82eeb883deb1e,0xbebeb5b5b1eeb1ce,0xc8eb8eb85b5b85b5,0x83d40f83d5b81c81,0xb5beb7eb83d88eb8,0x85b5b85bebeb5b75,0xb881e5b85b1c1c5b,0x5b0cd1df8eb5beb5,0x330fdb33030db0e0,0x30e5bdb0e5b3db3c,0xc33db333b33c0e38,0x105b0ed1df33433,0xeb3c3230f2eb0301,0x5b75b74b74beb4b3,0xe33c2335b35b5bdb,0x5b01e1df5e3220,0x22df270f2db00101,0xb74b74b3db3c3dbb,0xe33c20e30e5bdb5,0x616105b055e322,0x4beb4b3553552525,0x33551d55b75b74b7,0x414105b057e32332,0x4b35531e525251e0,0xd55b75b74b74b30f,0xe32332335b55b551,0xb5e35e05b2e01d0b,0xc1e3530f51d55b55,0x5b1d4b5b1e31d333,0xb0504fe35b5b4b5b,0x4b35532525161605,0x23320e31e55b74b7,0x5252533e05b055e3,0xb0b9c0b5b7878353,0xb130b0e22e35b350,0x1df330b0e30b2e30,0xb2822df33e05b04e,0x5b3d32df3932df2d,0x5b44b42df45b75b7,0x41e34341340e35b3,0xb2e05e1df03340e3,0x5b55b1e302e35e05,0x2df2e35db5622df5,0x35b85b5b85b1e3e3,0xa1f2e35b3e39c35b,0x6e1df8b1df4e3433,0x4805b088141df011,0xa1f300db0912df1e,0x2df141418182af03,0x1f12bfdb1f22dfe2,0xe4841a1f33f32dfa,0x5b833885b885b883,0x82e1443434233244,0x20e1002121211050,0xb74b84b0e581e121,0x120021143437eb74,0x112121255882e133,0x581e12120e18b30f,0xb243438174b74b0e,0x8080886e133123b3,0x109b0a12df00b00b,0x3e0b80b1133ee133,0x1330b0b1833111e8,0x1df0123230e130b3,0x5e31e41e05b2e09e,0x3632df31e455b55b,0xdf45b41e3142df2e,0x31be34c3832e4c42,0x2e0ce1df020e322e,0x5b55b5e31e41e05b,0x2df2e3732df31e45,0xae3833e45b41e324,0xe0115020e322e31,0x1415155e31e41e08,0xf4841e352e34314,0x2e31be34c3832e4f,0x92b92b91e2b20e32,0xbf70df2b1b91b72b,0xb1e2b71b71b2b2b8,0x2b4b2b2bd42df2b8,0xb2bfc9972b74b74b,0xb2b877b6b2b6b772,0xb2001b1baafcfc85,0x3b00ea1b22662203,0xb1e03b0ea1b0a3b0,0xb555e0606603b003,0x11661150133001b1,0xe51b0505500e51b,0x4e0662e02b01b]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2))
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2))
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 588 = stop_d_7.length := by decide +kernel
def stop_d_8_0:=[[w41,w10,w4,w1,w2,w0],[w41,w10,w4,w1,w2,w0,w5],[w41,w10,w4,w1,w2,w0,w3],[w41,w4,w1,w2,w0,w3],[w187,w10,w4,w1,w2,w0,w5],[w188,w10,w4,w1,w2,w0,w5],[w28,w10,w4,w1,w2,w0,w5],[w28,w6,w4,w1,w2,w0,w5,w3],[w28,w6,w1,w2,w0,w5,w3],[w28,w4,w1,w2,w0,w5,w3],[w153,w11,w4,w1,w2,w0,w5,w3],[w153,w4,w1,w2,w0,w5,w3],[w17,w10,w4,w1,w2,w0,w5],[w17,w24,w4,w1,w2,w0,w3],[w17,w37,w4,w1,w2,w0,w3],[w17,w21,w4,w1,w0,w5,w3],[w17,w15,w1,w2,w0,w5,w3],[w17,w29,w1,w2,w0,w5,w3],[w17,w6,w4,w1,w2,w0,w5,w3],[w17,w6,w1,w2,w0,w5,w3],[w17,w11,w4,w1,w2,w0,w5,w3],[w17,w11,w1,w2,w0,w5,w3],[w17,w4,w33,w1,w2,w0,w5,w3],[w17,w4,w49,w1,w2,w0,w3],[w17,w4,w25,w1,w2,w0,w5],[w17,w4,w36,w1,w2,w0,w5,w3],[w17,w4,w1,w23,w0,w5,w3],[w17,w4,w1,w346,w0,w5,w3],[w17,w4,w1,w2,w47,w0,w5,w3],[w17,w4,w1,w2,w0,w5,w3],[w17,w4,w1,w2,w0,w3,w8],[w17,w4,w1,w235,w0,w5,w3],[w189,w10,w4,w1,w2,w0,w5],[w189,w4,w1,w2,w0,w5,w3],[w136,w10,w4,w1,w2,w0],[w136,w10,w4,w1,w2,w0,w3],[w10,w55,w4,w1,w2,w0,w5],[w10,w24,w4,w1,w2,w0],[w10,w24,w4,w1,w2,w0,w3],[w10,w35,w4,w1,w2,w0,w5],[w10,w99,w4,w1,w2,w0,w5],[w10,w115,w4,w1,w2,w0,w5],[w10,w72,w4,w1,w2,w0,w5],[w10,w12,w4,w1,w2,w0,w5],[w10,w21,w4,w1,w0,w5],[w10,w21,w4,w1,w0,w5,w3],[w10,w29,w4,w1,w2,w0,w5],[w10,w102,w4,w1,w2,w0,w5],[w10,w11,w4,w1,w2,w0,w5],[w10,w11,w4,w1,w2,w0,w5,w3],[w10,w76,w4,w1,w2,w0,w5],[w10,w216,w4,w1,w2,w0,w5],[w10,w4,w311,w1,w2,w0,w5],[w10,w4,w25,w2,w0,w5],[w10,w4,w1,w2,w30,w0,w5],[w10,w4,w1,w2,w243,w0,w5],[w10,w4,w1,w2,w0,w179,w5],[w10,w4,w1,w2,w0,w98,w5],[w10,w4,w1,w2,w0,w5,w363],[w10,w4,w1,w2,w0,w5,w53],[w10,w4,w1,w2,w0,w5,w134],[w10,w4,w1,w2,w0,w5,w38],[w10,w4,w1,w2,w0,w5,w18],[w10,w4,w1,w2,w0,w5,w8],[w10,w4,w1,w2,w0,w3,w8],[w10,w4,w1,w2,w0,w8],[w55,w37,w4,w1,w2,w0,w3],[w55,w15,w1,w2,w0,w5,w3],[w55,w6,w4,w1,w2,w0,w5,w3],[w55,w6,w1,w2,w0,w5,w3],[w55,w4,w49,w1,w2,w0,w3],[w55,w4,w1,w23,w5,w3],[w24,w15,w4,w1,w2,w0,w3],[w24,w15,w1,w2,w0,w3],[w24,w29,w4,w1,w2,w0,w3],[w24,w6,w4,w1,w2,w0,w3],[w24,w6,w1,w2,w0,w3],[w24,w11,w4,w1,w2,w0,w3],[w24,w4,w33,w1,w2,w0,w3],[w24,w4,w25,w1,w2,w0],[w24,w4,w1,w23,w0,w3],[w24,w4,w1,w2,w0,w3,w38],[w79,w4,w1,w2,w0,w5,w3],[w71,w6,w4,w1,w2,w0,w5,w3],[w71,w6,w1,w2,w0,w5,w3],[w190,w11,w4,w1,w2,w0,w5,w3],[w35,w15,w1,w2,w0,w5,w3],[w35,w29,w1,w2,w0,w5,w3],[w35,w6,w4,w1,w2,w0,w5,w3],[w35,w6,w1,w2,w0,w5,w3],[w35,w11,w4,w1,w2,w0,w5,w3],[w35,w11,w1,w2,w0,w5,w3],[w35,w4,w33,w1,w2,w0,w5,w3],[w35,w4,w25,w1,w2,w0,w5],[w35,w4,w25,w1,w2,w0,w5,w3],[w35,w4,w1,w23,w0,w5,w3],[w35,w4,w1,w2,w30,w0,w5,w3],[w37,w72,w4,w1,w2,w0,w3],[w37,w12,w4,w1,w2,w0,w3],[w37,w21,w4,w1,w0,w3],[w37,w29,w4,w1,w2,w0,w3],[w37,w102,w4,w1,w2,w0,w3],[w37,w11,w4,w1,w2,w0,w5,w3],[w37,w11,w4,w1,w2,w0,w3],[w37,w76,w4,w1,w2,w0,w3],[w37,w4,w1,w2,w30,w0,w5,w3],[w37,w4,w1,w2,w30,w0,w3],[w37,w4,w1,w2,w0,w98,w3],[w37,w4,w1,w2,w0,w3,w38],[w37,w4,w1,w2,w0,w3,w18],[w99,w15,w1,w2,w0,w5,w3],[w99,w6,w4,w1,w2,w0,w5,w3],[w99,w6,w1,w2,w0,w5,w3],[w99,w4,w25,w1,w2,w0,w5],[w158,w4,w1,w2,w0,w3],[w115,w15,w1,w2,w0,w5,w3],[w115,w6,w4,w1,w2,w0,w5,w3],[w115,w6,w1,w2,w0,w5,w3],[w88,w6,w4,w1,w2,w0,w5,w3],[w88,w6,w1,w2,w0,w5,w3],[w72,w15,w1,w2,w0,w5,w3],[w72,w6,w4,w1,w2,w0,w5,w3],[w72,w6,w1,w2,w0,w5,w3],[w100,w4,w1,w2,w0,w5,w3],[w264,w4,w1,w2,w0,w5,w3],[w12,w15,w4,w1,w2,w0,w5,w3],[w12,w15,w1,w2,w0,w5,w3],[w12,w6,w4,w1,w2,w0,w5,w3],[w12,w6,w1,w2,w0,w5,w3],[w12,w4,w1,w2,w0,w8],[w21,w15,w1,w0,w5,w3],[w21,w6,w4,w1,w0,w5,w3],[w21,w6,w1,w0,w5,w3],[w21,w11,w4,w1,w0,w5,w3],[w21,w4,w33,w1,w0,w5,w3],[w21,w4,w25,w1,w0,w5],[w21,w4,w1,w0,w3,w8],[w139,w4,w25,w1,w2,w0,w5],[w139,w4,w1,w2,w0,w5,w3],[w274,w4,w1,w2,w0,w5,w3],[w281,w4,w25,w1,w2,w0],[w283,w4,w33,w1,w2,w0,w5,w3],[w15,w6,w2,w0,w5,w3],[w15,w11,w1,w2,w0,w5,w3],[w15,w76,w1,w2,w0,w5,w3],[w15,w4,w1,w2,w30,w0,w5,w3],[w15,w4,w1,w2,w0,w3,w8],[w15,w70,w1,w2,w0,w5,w3],[w15,w317,w1,w2,w0,w5,w3],[w15,w1,w2,w30,w0,w5,w3],[w15,w1,w2,w0,w361,w5,w3],[w15,w1,w2,w0,w5,w249,w3],[w15,w1,w2,w0,w5,w134,w3],[w15,w1,w2,w0,w5,w3,w152],[w15,w1,w2,w0,w5,w3,w18],[w15,w1,w2,w0,w5,w3,w8],[w15,w1,w2,w0,w3,w8],[w162,w4,w1,w2,w0,w5,w3],[w26,w11,w4,w1,w2,w0,w5,w3],[w26,w4,w1,w2,w0,w5,w3],[w29,w6,w1,w2,w0,w5,w3],[w29,w4,w33,w1,w2,w0,w5,w3],[w29,w4,w49,w1,w2,w0,w3],[w29,w4,w25,w1,w2,w0,w5],[w29,w4,w1,w23,w0,w5,w3],[w29,w4,w1,w23,w5,w3],[w29,w4,w1,w2,w0,w3,w8],[w102,w6,w1,w2,w0,w5,w3],[w102,w4,w49,w1,w2,w0,w3],[w48,w4,w1,w2,w0,w3,w8],[w9,w6,w4,w1,w2,w0,w5,w3],[w9,w6,w1,w2,w0,w5,w3],[w9,w4,w1,w2,w0,w5,w3],[w64,w6,w4,w1,w2,w0,w5,w3],[w64,w6,w1,w2,w0,w5,w3],[w16,w6,w4,w1,w2,w0,w5,w3],[w16,w6,w1,w2,w0,w5,w3],[w16,w11,w4,w1,w2,w0,w5,w3],[w16,w4,w33,w1,w2,w0,w5,w3],[w16,w4,w1,w2,w0,w5,w3],[w81,w6,w4,w1,w2,w0,w5,w3],[w81,w6,w1,w2,w0,w5,w3],[w6,w11,w4,w1,w2,w0,w5,w3],[w6,w11,w1,w2,w0,w5,w3],[w6,w76,w4,w1,w2,w0,w5,w3],[w6,w76,w1,w2,w0,w5,w3],[w6,w4,w1,w2,w30,w0,w5,w3],[w6,w4,w1,w2,w0,w56,w5,w3],[w6,w4,w1,w2,w0,w5,w110,w3],[w6,w4,w1,w2,w0,w5,w134,w3],[w6,w4,w1,w2,w0,w5,w3,w39],[w6,w4,w1,w2,w0,w5,w3,w18],[w6,w4,w1,w2,w0,w5,w3,w8],[w6,w4,w1,w2,w0,w3,w8],[w6,w4,w1,w14,w0,w5,w3],[w6,w1,w2,w30,w0,w5,w3],[w6,w1,w2,w0,w56,w5,w3],[w6,w1,w2,w0,w98,w5,w3],[w6,w1,w2,w0,w5,w110,w3],[w6,w1,w2,w0,w5,w53,w3],[w6,w1,w2,w0,w5,w134,w3],[w6,w1,w2,w0,w5,w3,w39],[w6,w1,w2,w0,w5,w3,w38],[w6,w1,w2,w0,w5,w3,w18],[w6,w1,w2,w0,w5,w3,w8],[w6,w1,w2,w0,w3,w8],[w6,w1,w14,w0,w5,w3],[w299,w4,w1,w2,w0,w5,w3],[w69,w4,w1,w2,w0,w5,w3],[w11,w4,w33,w1,w2,w0,w5,w3],[w11,w4,w49,w1,w2,w0,w3],[w11,w4,w25,w1,w2,w0,w5],[w11,w4,w1,w23,w0,w5,w3],[w11,w4,w1,w2,w0,w5,w364,w3],[w11,w4,w1,w2,w0,w5,w3],[w11,w4,w1,w2,w0,w5,w3,w61],[w11,w4,w1,w2,w0,w5,w3,w8],[w11,w4,w1,w2,w0,w3,w8],[w11,w1,w2,w0,w5,w53,w3],[w11,w1,w2,w0,w5,w3,w38],[w59,w4,w1,w2,w0,w5,w3],[w59,w1,w2,w0,w5,w3],[w309,w4,w1,w2,w0,w5,w3],[w169,w4,w1,w2,w0,w5,w3],[w169,w1,w2,w0,w5,w3],[w215,w4,w1,w2,w0,w5,w3],[w76,w4,w49,w1,w2,w0,w3],[w216,w4,w1,w2,w0,w5,w3],[w217,w4,w1,w2,w0,w5,w3],[w40,w4,w1,w2,w0,w5,w3],[w40,w4,w1,w2,w0,w3,w8],[w4,w70,w1,w2,w0,w5,w3],[w4,w33,w1,w2,w0,w5,w53,w3],[w4,w33,w1,w2,w0,w5,w3,w38],[w4,w33,w1,w2,w0,w5,w3,w8],[w4,w33,w1,w2,w0,w3,w8],[w4,w43,w1,w2,w0,w5,w3],[w4,w104,w1,w2,w0,w5,w3],[w4,w325,w1,w2,w0,w5,w3],[w4,w49,w1,w2,w30,w0,w3],[w4,w49,w1,w2,w0,w3,w38],[w4,w326,w1,w2,w0,w5,w3],[w4,w145,w1,w2,w0,w5,w3],[w4,w65,w1,w2,w0,w5,w3],[w4,w172,w1,w2,w0,w5,w3],[w4,w25,w1,w342,w2,w0,w5],[w4,w25,w1,w2,w0,w5,w53],[w4,w25,w1,w2,w0,w5,w53,w3],[w4,w25,w1,w2,w0,w5,w133],[w4,w25,w1,w2,w0,w5,w38],[w4,w25,w1,w2,w0,w5,w8],[w4,w25,w1,w2,w0,w133],[w4,w25,w1,w2,w0,w8],[w4,w25,w1,w354,w0,w5],[w4,w77,w1,w2,w0,w3],[w4,w36,w1,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 588) (nx := stop_x_7) (decHints stop_P 20682 [0x5f7ca2f7c03030e2,0x1131343f3538373f,0xf134c1314c37c92f,0x7c0227c7c176f315,0x272705005f807088,0x2d1f78554c882525,0x54f23200e300e30e,0xf0e340e370e370e3,0x372e32321e3232bb,0xe0706e232e20e3a3,0x4c7700fe20200e25,0x252e27270e20e755,0x25e3b7f13e33e23c,0xe313310e310e31e,0xe210e310e310e31,0x2e3135e080112211,0x292f313212121211,0x1312e3133e58531e,0x737c2c2c030312e3,0x27c7c0e22c3532c3,0x50e1f8070887c02,0x27c1252527271331,0x1b2f78554c8827c3,0x2f1372f3114c334c,0x3e5f63300e303e36,0x231334b4b1e3771e,0xf4e347e343e322e3,0xe41e080661166376,0x61e3141416161e31,0x331ae32e461f4843,0xe34b0e370e344f8d,0xe322e323abf0e340,0xd07e35b2e38d3303,0x1e053f2e080e0118,0x3c1e3151518183e3,0xae35b5b855a0f883,0x1e3771e3a7fcc331,0x1e3421df41e34b4b,0x3322e32319f711df,0xe011cc0be3cc3e30,0x183e31e086f2e080,0x3d8833c1e3151518,0xcc03e15e35b5b855,0x4b4b007700242df,0xdfa42df06552df60,0xb990011002002b42,0x3c6f9593d8995b5,0x101035f19330130,0xf0012e090909090e,0xd80cc6b063f100a3,0xcd6fcc0e100a6f83,0xad0dfbb4b0d52dfc,0x5c2f04b4b3d87077,0x3fe6f60082df698f,0x8c020a62df962df9,0x890e08d82f0208c0,0x95d2f983d89f6fbb,0x113096b3025f73f,0x15151818183f182f,0xcc11cc11cc6b1cc0,0x6b0b6fbb8553d881,0x100106b50100106b,0xc33133196f0e2f01,0x1e34b4b1e3771e3c,0x37f2df6f2df1e344,0xe011cc00e322e32,0x8309e31e045f2e08,0xcc333c1e31515181,0xe35b5b8553d881e3,0x6fb6000e414404f,0xc2b001b1b001c1c,0x9590e42e0992df40,0x43003401c95b91c,0x40e00e409090e433,0x332e44b0df046b04,0xfbd2df3323221e34,0x4b4b1e3771e3cd2d,0xf2f00e322e323433,0x5b5e31e41e05b2e0,0x34333c1e31e455b5,0x32208fe33e45b41e,0xfcc332321e312e32,0xe34b4b1e3771e3a7,0xe322e323c7f0e340,0xe011cc0be343e300,0x83e30044b3f2e080,0xd8833c1e31415181,0x22e326e35b5b8443,0x1e31cf32320e3133,0xe340e3b0f81e377,0x1155f0ae347fbe34,0x8342e33e41e080e0,0xe4841e3431414181,0x13b3b2326b3b6e33,0x4b3cc3c23213c30e,0x34b4b3c873773c5b,0x3b3061df3c63653c,0xb3b0e33c3b03c00e,0x11e313c3b53b83b5,0x6b086b4d011cc6b,0x3b3114d05007f6b8,0x3cc11515181813b1,0x40f5b8553d8813c3,0xb5b1b71b13311331,0xb0e4771e1bc91df1,0xe4991df5b65655b5,0xb41b40b2e5b0b5b5,0x41e1b41b41b554e1,0x3e41b1b5565f1b1e,0x4e41b0e41e1b5b1b,0x5b1e4540f5b55b5b,0xcc02121000e1ce4,0x60e04b1b1e0771e,0x2e022e0207b1df06,0x3067f2e01b2e0cc,0x11b1b110e010130e,0x14d010015151b11b,0xb553d1b1b1011cc1,0x11e010011e00e1,0xd1df2e00e411e011,0x43e03e4ed1b4e07,0x4041b2e027f2e04,0x1b51b10e41430e03,0x4401e404d1e01e45,0xfe41e02e4c3f41b,0x2003e12232243030,0x7700242dfcc00e,0x2002942df6604b1b,0x1b991b1b99001100,0xe3013003e3f4493d,0x909090e010104190,0xb0ab10ab0012e090,0xc0e01b1b3d1b0cc6,0xcc1cc00e1212249c,0xd52dfccf3fcc2122,0xb3d8707714f1b4b0,0xdfa8f6065f2f04b4,0xab0208c08c020862,0x3d8975f1b890e0ab,0xb3017fd3f9502f98,0x113f1023f0113096,0xc6b1cc0151511b18,0x553d881cc11cc11c,0x100106b1b065f1b8,0xf004f01100106b50,0x41413430e4343155,0x1b001b1b001c6604,0x42e0992df402e40c,0x3401b91b91c1190e,0x909094140e301300,0xab4042e0401e4090,0x5f01ae41b046b044,0xc1b2b01a2df1c054,0x95f4e40c2b1c1c01,0xf94ab4010f010f00,0x1c91b8903f1c9502,0x7f4143096b304048,0xf01e451b52d10e43,0x4b3f1e4007f6b585,0x406b1b03e46b0df4,0xb3636653531100fe,0x71c4b52255b2df5e,0xf11f21e44b4b1c0e,0x509002f594cd211,0x4cd130f30f448855,0x33b3b31151b58441,0x545510e4152d1331,0x22e3231331e43d48,0xe3771e3cc32320e3,0xc2df0e360e34b4b1,0x2e080e011cc06e39,0x33c0e302e31e085f,0x1e3cc315151818de,0xe15e35b5b8553d88,0xceb2321cc34b8f40,0xbeb87377eb5b4b3c,0xf3230e430e434b4,0xc141404112300f30,0x4805b088cc011ccc,0x14414412e300333e,0x4141818431443414,0x33e4843cc3c1cc31,0xe32131133443385b,0x53eb833eb5b2e310,0xc1e041e1bd3e3eb3,0x301e301c0800f3fc,0xe31c44eb81b1b80e,0x1c1c5b5b2e343eb1,0x5b81c81e3eb33c33,0xd1c65653d5b0e433,0xb1f2df3deb1c4b83,0x2bf6e44b4beb83d5,0xbd0f5b0b5bbe2df4,0x3d3d41b40b5bd0f5,0x481b3d1b883d1b55,0xf1b5b5bc3f41b3e,0x8580e41b0e45b1b4,0xd40f53d5b1e43d45,0x40f841b443d1e453,0x3de45b1e43d445b8,0x1b33eb0e34b0e303,0x1b8e3eb0e32b0e37,0x31e01c2e082e03d0,0x1e381c81c1e8308e,0xb85beb81e3eb333c,0x353404fe35b335b5,0x43eb5b33eb5b33eb,0x105b0a8f6e340e34,0x41e34495f402e414,0x343c31d4130f1eb3,0x5b1b5b1b81bebeb8,0x20e3100fe3442bf4,0xb1b1e3771e3cc323,0x322e32340e340e34,0x41e01b0e011cc00e,0x41411b11b348e33e,0x41b41e34333c1e31,0xf32320e3106fe33e,0x4c81e35c71e3ad2d,0x3e321e340e340e3,0x33e41e080e01104f,0x43141418184e342e,0x433e4841e357f2e3,0xb0e370e306e34ae3,0xb0e3eb0e34b1b33e,0x2e01b2e014f08e3e,0x1c1e1b308e31e01c,0x1b1e3eb333c1e31e,0xe300afe32e1b1c1b,0x3350e350e3443300,0x352e343e322e3231,0x2e080e011507e343,0xe3141615151e3044,0xe30e54401f585351,0xe350e343300e308,0x1500e322e3231335,0x155e31e41e080e01,0x1e343351e3141415,0xae342e32e401f484,0xe297f4e27c223e34,0x131313224f213137,0x5077f7070773e213,0x220e755b0f775e20,0x37c39e209f4e22c3,0xe310e323210e310e,0x706e210e310e310,0x224f37e212e3135e,0x31312e3133e5752e,0x3e321e32320e312e,0xe34ae340e352e34,0x340e344332321e34,0x115022e32313340e,0x5151e31e41e080e0,0x1f484351e314141,0x313227c2e25e32e4,0xf9e2131313132421,0x44a5f707077de297,0xe20e744b0f775e20,0x210e310e3222c234,0xe310e310e310e323,0xe27c39e209fce210,0x212e3131e41e0703,0xe3133e4742e2437e,0x1033103312e31312,0x2030303032020303,0xc2e072e0709e201e,0xe0704e2020040403,0x77ee200e21e0c8f2,0x323c4e27222e7c0f,0x5324203031533153,0x3ca23c1e2534353,0xe25e75e21ea00a0a,0x2044a7070774e241,0x20e744a77ce23c1e,0x2321e33e241e271e,0x2232e20e313312e3,0xe3135e21e312e313,0xc2323310e312e312,0xfe21e41e0703e27,0x43414345e23e4740,0x501e450500e41e01,0x642420e4fb440500,0x21e44b4b1e4771e4,0x2b02b2b3e620e4a4,0xe6a0e0a0402e42b0,0xaa03e42b43e61e41,0x3131e13130e11e40,0x2fa1313131131431,0xf32f1e1cbf01e136,0x1e1773e12120e187,0x11e7fa1121e34b4b,0x1e48080883e12213,0xe48431e135e13003,0x55b575734433aa33,0x1f757754450e455b,0x63e74b0e7664e75d,0x1e7570df4434f776,0x7547476776776446,0x551b0e55b0e570e5,0xb2f71e50b0b558e4,0x47456653e74640b5,0x56655447470e41e7,0x45b45b0e41e71e45,0xfe462e46556553e,0x1030447474c1f470,0x4042e00e43e01030,0x6d02626000e45e0,0xe020fb004b0e070e,0x43e02b0e0666d022,0x44662b62b3e0400e,0xeded8b2b64d06006,0x42e0570df2b8b44,0x1032e13310330e14,0x11e3133131313113,0x14b1e1773e12120e,0x106f0112340e140e,0x1e41e0803e122131,0xe48431e135e13003,0x5301530344330033,0x500e4053f0086f01,0x5f0077f0544050,0xbfbfb2626fbfb0e4,0x1e04b2b70c70c4b2,0x6fbfb203c4d3c4d2,0x42b00c02b2bfb06,0x2b0c8f0c5f1e00e4,0x6fba6fb0644662b6,0x34f2b0c440c0c2b,0x31513034a4002b0c,0xab0e045f0019130,0xe00b001e4505044,0x774b52250e460e1f,0x303301142002404b,0x40e00e402b051143,0xe4504b3f40f8f40,0xf403e4001e40c446,0x311330e14a5f40b5,0x313131313131e103,0x102e12120e11e313,0x112340e140e100e,0xe0803e122131149f,0x31e135e130031e41,0xe1344330033e484,0x1313130e10331133,0x2120e11e31331313,0xe140e100e102e1,0x221311121df01123,0x35e130035e0803e1,0x330033e58531e1,0x31131035e13300e3,0x803e11e313313131,0xe12120e130035e0,0x1140e150e170e14b,0x5e1233bf01e12213,0x330033e58531e13,0x31313130e2131330,0xb1441292f3324f21,0x120021e44b0704b4,0x4421442414144144,0x313244227723e44b,0x1431132e131831e1,0x18080883e1313313,0x30031e4116bf100e,0x31e131e120e124e1,0x833e484114b170e1,0x11221df3c1122e38,0x831e131334432213,0x331343311332e131,0x100e18080883e131,0x13003004045115bf,0x131e133e120e124e,0xe544585114b170e,0x321df3c1122e3883,0x1e13133543221311,0x13132e1334331313,0x8080883e1315fa13,0x2e1d5f17bf102e4,0x20e12ae13003e8f1,0x4b14b13e48431e13,0x33442e3aa37172e1,0x41e0234bfa1e1221,0x434143402e41e00e,0x4041e02b03e63e01,0x2462e41e63e0403e,0xe488f42b43e620e4,0x41e07472e44b44b3,0x1e324d8f01e4226e,0x1e20e313312e3232,0x12e31e25e0708e23,0x23e57504fe21e313,0xe31e21e31312e31e,0x203037c322331310,0x3201e20303030320,0xf2e0703e21033103,0x7709fe201e21e0c5,0x2e070271e22e721f,0x2240e0409bf01e27,0x4343535324203030,0x3e214331433251e2,0x44d41e21e4707077,0x1e23e47404fe202e,0x241e27472e44b474,0x35b2e343304e344e,0xe0118d02320e32be,0x14e30044f8f2e080,0x333c1e3141518183,0x882320e32344f38d,0x34b2e35b5b844a0f,0x32342e329f2e372e,0x2f4e348e345e320e,0x611662320e322e37,0x2e302e31e41e0806,0x63361e3141416160,0x1f484320e323e5f3,0x72e34b34b2e32e46,0x3e320e323312e373,0x2e20e343372e3232,0x442e07002fe2323,0xe202e303220200e2,0x444c774e254f300f,0x2e373227270e20e7,0xe3d7f3223c240e27,0x313310e311e32242,0x210e310e310e310e,0x112211332c0e36e,0x1e312e3131e41e08,0x31e2431321212121,0x3e48432332b7f313,0xe312e312e312e313,0x314c344113131e21,0x37c31e21434134c1,0x70887c0227c7c5c,0x527270330044b5f8,0xc32f5f8bf7c7c242,0x8c1f78444c887c27,0x23253b343339f733,0x53503b33b03c33b5,0x15573554b3552321,0xba80e3a003c6630e,0x115511e315665a5,0x13310665805b0885,0x8515335116161515,0x12b33510e56601f5,0x2122017e0161630e,0x50e050e01b0df500,0x5000e622e0200e1,0xf510013e0606082e,0x1501001616515101,0xe56601f585101151,0x11606010e0511e00,0x45430311e0116166,0xab00f2f00494303,0x1150505220500ab0,0x5b59f80011662002,0x300354452d801f0e,0xbb080e010101331,0x58055010012e0665,0x2f0e0166100e501f,0x521215055f1f055c,0x200e15570554b05,0xbb880e00e6208c05,0xd05665801f8bbdbf,0x16161515100104d4,0xf585151151155150,0x5108bb00e56601,0x11616611656012b,0xe32300e300e31505,0x80df53323221e322,0x4e313350e350e3e,0x3e30662e080e0115,0xe35316161515de35,0x30e0b6601f0b80b1,0x1f441b1e4366e35,0x1f01f4e40b4475e4,0x1f01f801f01f550,0x581e40b40f40f0b8,0xb01f40f501f0b58,0x40b840f0b401f1e4,0x1e2012fe26e401f4,0x4040e070e070e020,0xf202113030110cf0,0x9f0e070e0702e233,0x72111e0110050e06,0x10e755b0f77be2,0x33f27c06fe210011,0x116f0507707702,0xe755b0f77be2721,0xe020e02010011001,0x40402e43e04d1dfa,0x70e0fbf02020e01e,0x1434341440480e0,0x8e4041e0dc2e008f,0xf4dc4405e457b5dc,0x1e27c10fe2ae418,0x131dfb0f7b0f6e72,0x1031df28f454589f,0x733f203e21130301,0x99f531df700e707,0x5f0ebf01108f00e5,0xe755b0f77be2115,0x27c04fe210011001,0x231df7b0f3e7233f,0x96f731df1f21df55,0x710e755b0f77be21,0xb200b0b20155117,0xb0b00b000b000b,0xb0b00b0b0492df0b,0x589f79f1e40b2e40,0xdc7dc82df7f1c252,0xf1434341440481c7,0xddc69f05099f531d,0x2d3e403e42d0dc02,0x4c4f44a5f5e45dc5,0x4be21c2df02fe2be,0x3e73e200e50589f5,0x70e57524214411e4,0x272113434110e255,0x12e4b0f4745e246e,0x41de243e21441144,0x412421e43e73e214,0x3e4745e241414414,0xe40b43e0bb0f6e0b,0xfb0f55b0fb0f40b2,0x18f2e48b0fb0f8b0,0xf5e4b0f458581e4,0x38d2df8e38e4744b,0x11ebf03320e32be,0x2e343433e41e080e,0xf2e3431414181831,0x3433e48420e3232c,0x2e342e34372e382e,0x32320e3132323e34,0xb1b1e3771e36d2df,0x2333f2df0e340e34,0xb2e0b9f00e323e32,0xe302e31e0c9f2e01,0xb1fdbdb3cf1e1b04,0xb1e3141df332c1e3,0x31b1e32e1b4cf1b1,0x7990203e21e32cee,0x29742df6694b7997,0xf799779920221001,0xe23b2925cf9a9c0,0x93b93b201e2db009,0x1e28c2923b93b93b,0xb77c0f71e23b93b9,0x2df28c2e23b3b223,0xc94b78c7792e79b5,0x28c2362df8c696a8,0x218c8c9172df8c19,0x9f97c0f790e7923b,0xe28c0e26cf26f9ad,0xf7702fe27cf94d90,0xe21e70e27222e7c0,0xc22a4da941df28c1,0xfb6990b992000e28,0x991b1b9970f70f96,0xe940040b90e00c2b,0x90e07b97b970f9a0,0x3b9db0090b093b0b,0xb93b90b090b03b9,0xb3b0e0b7b4d8cf3b,0xb2e03b2e03b08e20,0x12e0102020060603,0x2851df2e072e0202,0x702fe2721e02202e,0xe00e23b222e7c0f7,0xe20221e023b1e21,0x6e03b2e03b00b0e0,0x1b2e0551dfce0404,0x1b1e021e02000b00,0xf003b1e01e0ba1ba,0xe41df0b1b0b1e0f9,0x8e00b8e03b002e0b,0xe090e0902002fe2,0x9920221001200669,0x51df90b9c0f79977,0x1e203301e23b2920,0xab20209090909020,0xb77c0f71e21e00e2,0x2df2003fe203b223,0x94b70079770079b5,0x2ab2262df069608c,0x202108c0272df010,0x9a0af97c0f790e79,0x1e28c0e2151dfacf,0xf7702fe2251df009,0x270070e27222e7c0,0x28c22a001af28c1e,0x2024402420b900e,0x4090e090e0906690,0xf2290940042e00e,0x2003b092001b9797,0x90e0909090903302,0xdf3b2e00b00ab3e0,0xb003b0e0b1b0651,0x10f920492420900,0xb009002b9e92df09,0xbab0e049440090c2,0xaf9010f03a2df000,0xf91b9b9e9f70f9a0,0xb0910f0b21e09bca,0xba1bacafdb00920,0x1dfdb010f0e0b01e,0xb780df0bac8f0075,0xdb0b00b1b0b03e0,0xb000b01e0b01b0,0x603ba92200b010f0,0x70f2e71e20a06696,0x2df12cd0b440b4b7,0xa0900afa9111f5c,0x20b22cd20b0b7722,0xa33db23b2a3e21e7,0xbc0f0b72e20b1e27,0x3c1e211f0b2270b0,0xe21000f3c2d2df01,0xf3c4b7001e700775,0x2bd23d2df04a4000,0x7070773e209cf0db,0xf9f0a0751df651df,0xc0f2e7201e2bd0e2,0x77ee200f22dbaadb,0x200f4e27222e7c0f,0x21103b3c1e01100e,0x443c0e070e071e,0xf305d2df301102,0x2020db07221e0110,0xbc0f7db2e7231e02,0x8e23b23c2db0b0bd,0xc2700720e7db7203,0xb1e200f022a00db3,0xf9b6767d0f7b0e0,0xf7b0c0f09b4b7bc,0x40b441e0b04b09bd,0xb1b0b9e2df0bdc0b,0xd0f7bee2dfdc47b0,0xc0f1b77c0fc0f4dc,0xe0b9b1bc0f1b9b9b,0x1b0e0be41df0b1b3,0x79b1b40f1bdb0e0b,0xbd0f5e0bc0f0b79b,0xb7c0f40f7c0fdb0,0xf9b0e0bd0f0e0b7,0xf6e0b5c0e0bdb9b4,0xc330e0bd0f0e0b40,0x111e05b0e080113,0xe0440b1103b3c1e,0x1af11032f2df301,0x2db300300b2e0caf,0xb79b0db3c02470df,0x30db03c0e0b40f79,0xb000b22003b03c23,0x63b620e6000b3300,0xb60b6a3b3ba3b3b2,0x553b553b1e6a3ba3,0xaf0e626221e6fb66,0x1e64b4b1e6771e63,0x3b2b6b3e610e6561,0x53b563b2e62b3b6b,0x1e61e53e62bce63b,0xea212c13b12120e1,0x1a2e11e61ea10b11,0x1e1261df3b2e162f,0x2120e1d51dfc51df,0x16114b4b1e1773e1,0x68600fe11e63e86e,0x670e0b5e7166e13e,0x7664e75b2f0e7576,0xcf77667757754b0e,0x51e6540f7b57b66c,0xb23b3b0656567567,0x3b3b003b3b203b3,0xb1e03b3b662e3b0e,0x6d3b26263b00e63,0x3b3b4b3b3b073b3b,0x6d3b103b03c010fb,0xe3b03b02b3b3b066,0xb04d03b0063b0e60,0xb64d066d52e62b62,0x57b2b7b66eded7b2,0x3b12120e16065500,0x3b1013b003b212c1,0x2e12120e13b5e15e,0xe150e160e14b0e17,0x3b03b3b03b083b6,0x1e13e585ce13b2e1,0xe3b2a23b93b2e18,0x9ab03b010f93b292,0x660b440ba3ba3b00,0x4b776ba22a664004,0xb3b3b0b3b220b00,0xb6b3ba1331220b3b,0x3b10f0b3b0b06603,0xb00b6b3b0b10f0b,0xb3b3b1e0b7baa066,0xe3b0b3b0b60b60b0,0x3b10f3b2a3b3b2a0,0x3ba3b0e0b3b10f3b,0x3ba92dfa3ba663ba,0xb2626fb6b0e65e1f,0xb2b76b77b4b6bfbf,0x53c6b3c4d150e3b4,0xb2b6bfb3b66fb6b1,0xb3b0e63b62b3b6b3,0x2b3b07f6b2af3b53,0x2b6fb56fb52e62b6,0x7b5ccf2b0c660c0c,0x3b12120e1656552b,0x3b1013b003b212c1,0x13c5e153b53b83b8,0xe14b0e172e12120e,0x6b086b6e150e160,0x58501fe13b105058,0xa8a833a003c5e13e,0xb2123b13b2120e1,0x1880e1330e10b44,0x121210b3c3c0b16b,0xb814b70e13110b3,0xb122133810b881e,0x660b60b11221e13b,0x810b1a3ca3c2e133,0x12c13b12120e1a8a,0x3b0e13e89e156652,0xe128e1566511bcf1,0x66585114b17ae120,0x161e150e181e10e5,0xb6063b3b03b03b2e,0xe6262c63b2e61e3,0xb3b3e63b1e03b262,0x63b3e63b63b03b02,0x2b4e620e628e61e0,0x72e64b64b3e688f6,0x1650e615e6500576,0xe3b0e33b3b03b03b,0xb3b3233b3b11e315,0xb083b3b0118d3b23,0x13b03b02af3b3b03,0x51518182e13b313b,0x3238d3b13c338d11,0x7b5b855a0f88213b,0x33b34b3b17b337b1,0x161df3b133173b3b,0xa3b3c363b3b363,0xa0e3511e61ea0e3a,0x662663233b6172f3,0x311e6802b0886611,0x16163b663634d613,0x4af0e61633611616,0xe661f68626216323,0x663634b64b613312,0x6532e163161767,0xb03b3b0b3b0b3b,0xe3b0b0df23b6e20b,0x13b261e270e3b70,0xb03b3b023b213b1e,0xe00e23b223b66073,0xe766a7702fe2721,0xe260e2500523b1e2,0xb93b0e23b2260650,0xb0b90b0e3b0ba0b3,0x3bab03bab03b8c93,0x1262273b73b1e2a9,0xcaf76b2e72022100,0x33423b23b1e2a44a,0x6a3b73b73b201e24,0xb3b528c23b1e23b6,0x2623b277a71e23b6,0x3b0ba0ba8c3b23b2,0xe73b5e20ba0ba8c,0xbaa13b261e20e73b,0xa0df3e723b2158c3,0xb4d528c1e2a66a7f,0x20e766a7702fe256,0x50e260e25775271e,0xea00fa0e28c22656,0xa6e212e4141eabd2,0xe4241e25e7f60df2,0xf1e21e43e73e21,0x474ee24227e42422,0xb000e241e271e23e,0xb0b0662c0b0b000,0x66561dfab7e400b0,0x7e4ab0ab01babab0,0x1b44d8f5e461b61b,0x23030e13030e1be4,0x1001e1001e10216e,0x1e27c21200e160e,0x721e11e21e072e02,0x1e11e23e57502fe2,0x210e20e10111e210,0xe13030e13030e10e,0x1e2932df01e1ab01,0x7c21016100110011,0x5445876b2e7201e2,0x7070201e213311e2,0x571e21e11e205050,0xdf30e1221210010e,0xe23e12df30e13f22,0x60e14b71e1771e15,0xe7201e27c21250e1,0x2fe21e11e21e5783,0xe2171e11e23e5750,0x960e210e20e15111,0x766042df66fb96fb,0x1263b2664b4b667,0x9a61df2b99696616,0x861df6944662b2b9,0xdf691e649540b9a9,0xa9a91e62b92b9661,0x66550e62b1e65959,0x6771e6a52df0e6fb,0x20e6a621e64b4b1e,0x96661df610e65616,0xe60e2b9961df2b2b,0x9590ba9a0b96dcf2,0xe51ea3e62b03fe65,0x620e6ab663e55e61,0x1e64b1b1e6773e62,0x10e6061620e63b62,0xe61bab0abab06ab6,0x61b61e00b0e00b03,0x503b3b03e61b03fe,0x64640505005e6500,0x266fb96fb9622422,0xb667766042df660e,0x661601263b2664b1,0x662b1b991b1b9960,0x4093b0e61df690e4,0xab9ab9ab601e6400,0xb9ab9ab9ab9601e6,0x221e6550e61b1e6a,0xe626221e6fb6626,0xb4b1e6771e6a52df,0x6561620e6a621e64,0x948f1b2b96ab610e,0x9a0b9638f3e60e2b,0xe62b03fe659590ba,0xe13e55e61e51ea3,0xc2dfeb2121c61df9,0xbeb87977ebeb4b97,0xb93b6b203e4344b4,0x1fcf911343411203,0xf03e4809089ecf01,0x1811441130f0e030,0xf6b1571df0141418,0x3e48416bf11411bc,0x4411e4144106b6b0,0xe1c61df111e411,0x12130e170e14b3e1,0x1212c3b1e1221e12,0x1e43e85e1221121e,0x46e1a470df470dfa,0xa88a3e4842e14ae1,0xf0ae14111e4181e1,0xe1001e1001e10d1d,0xdf110e2113b1df01,0x2614b4b1177114b1,0x80101e122113b01,0xf101331300364468,0x11e01e608080e158,0x1016110e682e181e,0x1dfaa1df3e1e71df,0xe12120e1ab01e11d,0x1216114b4b1e1773,0x1e1221e1bb1df3b1,0x1e01e6880880158f,0xa03e68602fe182e1,0xa0e162e11e61e10a,0xe1c82df8b5e168f1,0x1e1ab01e1c12df91,0x11770e1221832df9,0x1f42df3b12614b4b,0xf8581df8101e1221,0x81df0e4661e8c70d,0xe13313aa3381df61,0x11ea1e61e858f102,0x81df1a16110e685e,0xe1d82df032df3e14,0x120e1d12dfa12df1,0x6114b4b1e1773e12,0x1221e1772dfa1121,0xe8781df0e8158f1e,0x606fe11ea6af2e61,0x2e11e61e11ea3e68,0x442e1681df1a0e16,0xe416c2df0e141441,0xcf2df2e44c4c4410,0x71df11681df481df,0xc70dfc70df8868fe,0xa1fa1f881df1e488,0x1df14141818081df,0x4162fa1f1981dfa8,0xe4c70df8a1f83e48,0x51e74b1e76764e71,0x1e71b661b71b7577,0x56776771e651b1b5,0xf756565676767567,0xf132df1e7577d81d,0xe74b0e766ce7e82d,0x91df71b70e657751,0x7091df7d46467af1,0xa6f5b7d450b2e70b,0x1b71b7667676455b,0xe71b1b1e6591df1b,0x71e65565f0e1b555,0x5676767567567767,0xe7577691df75656,0x74b0e7662e7232df,0x6291df71b757751e,0xb6f8af51e7f81df6,0x6756756776771e65,0x7891df7565656767,0x666e1b70e1b71b57,0x1df4e41e0b41b41b,0x4e81df6c1e67af39,0x91df1b5e45e0b41b,0x3e0b1b3e41b1b665,0xe46ccf0b60b0b7e4,0x72e6763e7ce434f1,0x1e41e0b4b47472e6,0xb1e43e61b2e67af6,0xb0e60b6465e41e0,0x7ce461e44e6ce466,0x41e747476673e43e,0x441e71e47766771e,0x5c71e4677677be47,0xe45c475575c5c75c,0x91df5b75b70e45c0,0x4d81df7b55891df6,0xc1f5e47b5b5b7b5e,0x2f5b5a91dfb91df4,0xcc4bd40e10b9e45b,0x7eb4b8cceb2121cc,0xfeb2b1f5e44b87ad,0x4112eb00f341df00,0x8cceb11cccc141bd,0xb1fb1f3e488adeb8,0x41cc41b1feb9cfeb,0x1844144141414414,0x1cccc1cccc141418,0xe11e4ad8ad83e484,0xeb4b9cceb2121300,0x93b6b205e44b8797,0x2241343bd421203b,0xe4809089cc011cc9,0xbd411b1f0e0b1f03,0x1cc0141418181414,0xe4841cc11411cc6b,0x411e4144106b6b03,0x62646fb6611e4114,0x46264b0e670e6462,0x61620e63b6262646,0x2b92b2b93e616363,0x65959aa9aa93e62b,0x61e51ea3e62b03fe,0x1441be243e23e55e,0x14412421e43e73e2,0x663e4745e2414144,0x74ba82df6cdfb6cd,0x15512aa2fb6cd4b7,0x655aa662b2b5e6cd,0x6563b600e61b62b6,0xd62b3e66d0e62b60,0xb0ab0ab00e25566e,0x71b1b1e02002ab0a,0xda1df4b1b4b1b71b,0x2ba1df661df0b1df,0xa1df00ea1df23b3b,0x21b71b1b74b1b1bc,0x23b3b27001b23b3b,0x29af0258f00fa1df,0xab0fbabab0e6033f,0xab464601bab0ab,0xb04a2df0e0ab010f,0x1bfb6c2626fbfb0a,0x3b21e01b1b71b70e,0x61b1b151e015201e,0xfb3b6fb01e61b61b,0x60c1b1b6fb06fb56,0x500503b3b00e1b6,0x2b1df00606563b6,0x1b2e0101101069f,0x12121e130130e15e,0x100e160e100e102e,0xe1221e1cb1df0112,0xe03e51b502fe11b1,0x8080109e11e01e11,0xe1010df2df100e1,0xdf10133130035440,0x100e108080e1fa1,0xe12e06650e1ecf10,0x5814b72e12121181,0x122113b01201010e,0x70e07c000e22e161,0x1b2df04040e080e0,0xe03030e011303011,0xe080200e29af7c1,0x10050e02b1df0e07,0xb2727b75e0111e01,0x27c020127c125257,0x7b17b78554c88200,0x71df10e011e010e0,0xfbabab0e60e21e0e,0xe6001bab0abab0,0xdf0e0ab0403df006,0xc2626fbfb0ab0503,0x1b1b71b70e1bfb6,0x151e015201e3b21e,0xb66fb61b61b61b1b,0x6fb56fb3b6fb06f,0xe1b660c1b1b6fb,0x6563b60500503b3b,0x16f05b1df0060e0,0xe15e01b2e0101101,0xe102e12121e102,0x1df0112100e160e1,0x2fe11b1e1221e1db,0x1e01e11e03e51b50,0x18808801fa1df8e1,0x56601101ab1df0e,0xe120e124e182e11e,0xe566585114b1701f,0x12100e181e108800,0xe1221e1eb1df3b1,0xab06ab68e1616560,0x6ab3e6061bab0ab,0xae61b61e00b0e00b,0x61b4e61bae620e62,0x503b3b07672e64b,0x263b0e626608e650,0x20505001600e616,0x1e2403df2e072e02,0x770afe2721e02e20,0x2e00e23b222e7c0f,0xe023b1e25e03b03b,0x220221e0603b060,0x3b023b212e0100e2,0xe6061e21e673b03b,0x6760afe2721e03b2,0x7672e64b6761e23e,0x221e62e261e25005,0x1600e6160e23b226,0x3df2e01b2e0cc00,0xb2e10010130e0305,0x10015151b11b11b1,0x21cc01011cc114d0,0xe1b553d1b1b2100,0x2e04b01b010011e0,0x6b1df010011e0707,0xe02011e0160e060,0xe02e682e06062e02,0x612b602e60610012,0x1161166166161661,0x61f6862166216616,0x4b64b610011e02e6,0xe1661611e67672e6,0x6260100fb1df0e03,0x72e02026060620e,0xe01001220200e21e,0xe7554c770cfe2725,0xe071223b23b0e20,0x23b23b0e272e0701,0x608b1df0a10e012,0xf7c0e212215e260e,0x1df0508807807c9a,0xc2724c71e010015b,0xc7c27c127c125257,0xdf78554c8827c027,0x1700814c004c1d81,0x9b1df68f10fb1df0,0x12211213110e2500,0x140e140e100e103e,0x21e1212c01e1221e,0xe10c1df100e12211,0x10111e01e41e0802,0x145e103e142e183e,0x1e41e11e03e4842e,0x4ab06c64462667e1,0xab4402b1b1b2b99,0xffb90e6400403b3b,0xc2b0c6c2bfb696aa,0x51c6c5a70f6ca6c6,0xc2b2b6c98c1dffb9,0xc1c6c70f6c6c666,0xc0efb70ffb6c6cfb,0x61c1c0e6c0cfbfb1,0xffb46c22fb6c2646,0x2b76c70c4b2bfbaa,0xf2aab6c262606c4b,0xc31c152a3b6c3b70,0x1dffb9c1dffb1536,0x6c2b2bfb6cfb66ac,0x6ca6c1e66c2b2b0c,0xf6c5ae9f70fec1df,0xb60c2b503f1cfc1d,0xafb0e6bc1df6fb62,0xcfb5fb6fba670ffb,0x660c0c2bfb6fb561,0x5a2b0cae81df2b0c,0xdf565656a6a52b0c,0xe65f7fadc1dfcc1,0xabab06dab2626ab0,0x20fbabab1babab07,0x372df01020ab08c0,0x1bed3e1b0e010ab0,0x3b08b46462d1dfed,0x2e61b61b51e0501e,0x6d066d566d3b66d0,0xe1b66eded1b1b6,0x6563b60500503b3b,0x44008f03d1df0060,0x66fb6cd226226060,0xb774ba82df6cd0e2,0xcd144120b0b24cd4,0xb0e4cd2b2b6603e6,0x604661b62b1e40b0,0x40e61e462b1e460b,0xe61e40b0e4ed42b6,0x6d026260022e0200,0x100b004b0e070e0,0xb0e0666d4e010303,0xe03b5e0600e63e02,0xd02e62b62b4e0664,0xb66ed0b8b0b60066,0x2e411e46062e00e0,0xb4b06d8b26266d01,0xf0204bd44b2b7078,0x666d8b3e420bd000,0xbd42b08b02b2b6d0,0x40440f9f0bd002e4,0xa66d01e462b62bde,0xb4d02e4ed48b466d,0xed1b1e61b1b4e402,0x1b44b1b71b5c0e1b,0x1b66ed1b5e45e0b4,0x3e0b5e41b41bed3e,0xb2e4ed462b62b3e4,0xed1e46ed0b60b0b8,0xe40b2e41e0b41b44,0x1bed2e1b01fe40b0,0xb1b0b0b1b71b5c1b,0xb1bfe2df1b40b0b1,0xb1bed5e1bed1b41,0xe1b40be41df0e1b,0x7b7bed0b1e8b4c3f,0xb4eded8bed40bed,0xf7b448bed40b7b7b,0x20e01e418f0b6d1d,0x80e070e0b82df020,0x434003df30414404,0xd1df0e03030e0414,0xe08e4041e07b2e03,0x1df0405e457b57b3,0xe46d1df47b41e05d,0xe18d1109e41e0406,0xe11b1e1773e12120,0x72df8c112150e160,0x83e1b101e1221e18,0x130e103b3b01e51b,0x3e51b503fe1363f,0x3b3b011b1e103b3b,0x7e2df01121e37e10,0x72e12120e1221311,0xe150e160e14b0e1,0xe3115e0803e13003,0x303003003101300,0x58511337e1313133,0xe313311033113e,0x70e0782df02020e,0x6a2df04040e080e,0x9d1df1e01020e31,0xe3002b0df5e07b2e,0xb5b5b7b300e30e01,0xdf060f1c1cad1df7,0x33cd1df0e033bd1,0x7b7b5bdd1df7b7b0,0x337b0e0337b07b5b,0x330081df03030e0,0xb08b0e6226466003,0x4b4b8bab220228ba,0x123b3b2994b778b7,0xf8b8b2b8b8b66100,0x1df9ed2b8b8b6f1d,0xa861df6964e1df3e,0x68b5c6f8b5a5cf8b,0x8b2bba1df8b8b66d,0x66e1df5e1df92b8b,0xb5aacf8ba8b38f69,0x7e1df7d7e8b5d3f8,0xe628f8e1df181df,0xed2b6d8b2626ab8b,0x77b81df8b78b4b4b,0xfb1e1df0e1df4b2b,0x52a8c8b8cae1df2a,0xf1f8b472dfbe1df1,0xb2b2b6dba1df8b15,0xed2bed2b8bee1df8,0xdcf0e61e1df0e1df,0xa6cf26f7f1df8ba6,0xb525f73f9f1df8b5,0x6da66d666d662b62,0xb2b66d566d566da6,0xf81df2b8b66eded8,0x6a6a52b7d5a2b7da,0x1df56af6569e1df5,0x265f21dfade1dfce,0x608b226d8b48b466,0xb4b4bed2bab8b262,0xf4b2b77c81df8b78,0x1df2afb4e1df3e1d,0xf1df152a3b8b3b2f,0xd8b666d8b1538b33,0x1df2b2b8b8b2b2b6,0x6e61df0e60f1dffe,0xf051df8f1df8ba8b,0xe3faf1df8b5a151d,0xd666d662b62b517f,0xd566d566da66da66,0x2b8b66eded8b2b66,0x2b7d5a2b7da091df,0xdf6561f1df56a6a5,0xfa5f1df4f1df5381,0x1ab012213015031d,0x1614b1711221221e,0xe12211052df3b125,0x51e8ef1df88b8101,0x5f191e10db8b0544,0xe51e8ca1df101e13,0x18b251df8b980df1,0x810e582e113f191e,0x172e12120e18d1e1,0x112150e160e14b0e,0xf1e1221e1972df8c,0x1e8df1df0e81ca1d,0x18b7cf8b980df1e5,0x83e58503fe183f2e,0x4667e11e5181e11e,0x977999c1dffb90e6,0x1293b28b94b4b9,0x9512df0c99fb9661,0xdf96312df690c2b9,0xdf9a96b94e1df3e1,0x1dffb96fb6959012,0x2d1df6692b90c9da,0xbfb59702df9a96b9,0x191df8b0c8bfbfb6,0xc1dffb0e6131df6b,0x2df0c4b9ac1dffb5,0xdf4b4b0c2b7977a0,0x8c6b296d1e1df0e1,0x72df502df192a8c9,0xfbda1dffb15c2f95,0xb0c2b9b02df0c2b9,0xe1df0e6902df60c2,0xf9612df6b91e1df0,0xf9812df602df9ad9,0xa6fba2e62b62b5d2,0xc0c2b6fb56fb56fb,0xb6ba291df2b0c660,0x65656a6a52b0c5a6,0x65231dfa802df6b5,0x991b1b996c90e626,0xf1dffe1df90c2b,0x6fb690e64004093b,0x9cd92b90c9aaffb9,0x9fb959112df9a96b,0xb9d02df96b96692b,0x391df0e0cfbfb6bf,0x6c1df06cd6679f6b,0xe7e02df4bbc1df6,0xa26d62e1df4b4b2b,0xb2b66cd3e615512a,0xe62b62b6655aa662,0xfb0e62b65656a6a0,0xb0e655660c62b3e6,0x412df0c4b9fbaaff,0xe1df4b4b0c2b7977,0xb93b6b296d4e1df3,0x915393f02df192a3,0x2b90c2b9fbfb66fb,0x712df6b9cd1e692b,0x2f9912dfcd9a0af9,0xba6fba2e62b62b50,0xc0c2b6fb56fb56f,0x5a6b6ba7af2b0c66,0x6b565656a6a52b0c,0xc91301589fa212df,0x614b4b117711011c,0x12211152df3b1251,0x8899522df899101e,0x422df19096b05449,0x598989ea1df105e1,0x222df1916b96b959,0xf0e1cc1e10e585e1,0x4b4b1e1771e10c1d,0xdf8c112150e160e1,0xea1df1e1221e1a72,0x9590e89322df8891,0xfe1122df16b96b95,0x1e186b6b83e58507,0x446242fb997e11e5,0xb991b1b990066262,0xdffe1df90e4990c1,0x90e64004093b00f1,0xb9799c1dffb90e29,0xab601001293b2001,0xab60ab9ab9abab06,0x9ab9ab9ab9abab06,0x1b0c1bfbfb6bfbab,0x2429fb9531df6b1b,0xdf1b2b90eab26466,0xdf690c2b0c2b9732,0x6e1df5e1df464632,0x32df9a10f910f6b9,0xb6fb9545f95a2df3,0xdffb8c1dffb2622f,0xb4b2b7971b4b9ac1,0x192a8c98c6b290ea,0x15f2f9672df432df,0x6fba6fba2e61b62b,0x660c0c2b6fb56fb5,0x5a6b1ba591df1b0c,0x6b565656a6a52b1b,0x2120e1599fa532df,0x1b1b991011212330,0x3013003544981b99,0x110e211cc01e130,0x252df01201610101,0x909090103e12211,0x10e51b5e1ab13e09,0x89101213cc12122e,0x59590e89c32df1b,0xe1313b32df11096b,0xe10c1df0e121223,0x2150e160e14b0e17,0xe1221e1b72df8c11,0xe106b1b03e58505f,0x752df8109e105501,0xf18b0e11e8d80df8,0x550e1c61df19ef2d,0xc31f1df57e1df0e4,0xa1df102e133133c3,0xfcf19ab100e11e8f,0x1af762dfa56650e1,0x5814b72e12122e1a,0x1352df3b1201810e,0x2b68b662e1611221,0xf691e2b303df2b8b,0xa0b6d68b6446312d,0x1df68b1e645540ba,0x2e6632df691e2b0b,0x1eaab602620e6262,0xb62b1e62620e61e5,0x566767664b64b668,0x612361df3b662266,0x1f76b2e720225510,0xe23b290e28baa6b2,0xb73b201e28b006b1,0x291e23ba3b6b3b73,0x5e23b6b3b6bae28c,0xdf73b3b73b2778b7,0x100123b9263b6842,0x64462b76b2e72022,0x446446022df691e2,0x1e24334cf1df66b,0x91e21e63b73b73b2,0x3b5ab603e6a32df6,0x74e2142df60e23b5,0x2622767664b670e6,0xb8000e106123b61e,0x12dfa0f88b0e5b8,0x422df1930038b55,0x8b080e010101e133,0x32df13e050332df0,0x2ab00202123f0e0b,0x202ab08b8b00e121,0xdf7004b08b7d88b8,0x110e020200606c42,0x2b2b5b2b852df860,0x91331300364462b8,0xf68b336336722df6,0x2b080601616002d,0x32df6010011e01e6,0x342df3e6ab603e6d,0xb64b6661f6826262,0xdf000e1616767664,0x7202260026200452,0x4f1df446b4c76b2e,0xe23b23b3b23b0e2,0x30330d22df091331,0x70201e2302df06b3,0x8c200e20506b070,0x32df0010010e28c2,0x4e2ab008c00ab00e,0xb2774c72e2442df0,0x23b3b270070723b3,0x1212e2606d42dfa0,0x7952df786b0e02e2,0x12df6b4c84c8775c,0x15f1df8e1df45452,0x30e22df6b1130301,0xe202402df6b30,0x6b800e7086b9af7c,0x13d1df00e50532df,0xdf01104f0e72df01,0x79d1df08c08c0f32,0xc27c127c12525272,0xc02542df642df7c7,0x91df78554c887c27,0xf01700814c004c16,0xe42df481df10452d,0x4b771b0e790e2500,0x303df8b512df94b7,0xe796f1df8ba61df9,0x95b8b522df90e790,0xb7791e7ef1df8b5b,0x2df90e790e791b71,0x791b1b48f91b1b73,0x1b1bc32df90e790e,0x2df04fe71b1b75f9,0xf852df752dfee765,0xe7952df77581df59,0x282df0e81fa1df10,0x61df1072df0e11e8,0xdfa9e1df5656511b,0xe128e1a941df662,0x6585114b1701fe12,0x50e181e1a88a0e56,0x221e1c72df8c1121,0x1df68e16165650e1,0x1e2b382df0e2b60b,0xa0ba66d3e6902df6,0x620e62ae61e50b0e,0x4b64b3e688f62bae,0x55e61e51ea7672e6,0x26461dfa1e6223e6,0x1b6063e51650e616,0x3b0066d4e61b2b3e,0x20e628e65005003b,0xb61b3e688f61bae6,0x503b3b07672e64,0x6561dfa1e622ae65,0x20505001650e6162,0x12df6b721f3e723b,0x28c1e27f1df8baa6,0x70afe28b6b8b6b2e,0x3b77271e22e721f7,0x462df8c1e24e73b7,0xda662df6a8c3b63b,0x18c0e28c228c22a4,0x720213ba9f8c8c3b,0xbaa712df6b721f3e,0x6b2e28c2e28f1df8,0xe721f770afe28b00,0xbab0ab07ab271e22,0x562dfab1e270077a,0xa00762df6abab060,0xab0100e28c22ab22,0x72b3e723b210b9f0,0xf2e6f12df61e21e6,0xc52df6de21e5bf1d,0x4b6761e23e676be2,0x2e261e21e57672e6,0xe6160e25226221e6,0x482df8b880e01650,0x12df602df8a0f88b,0x4d8b309f1df8b558,0x2e182f01122df130,0x8d4d18d015151818,0x218d8b18d118d11,0xafbb855a0f8821ab,0xb818b008b108bb08,0x104d5078b4b0704,0xf060b62dfc62df10,0x31df0d72df0165f1,0xfcc08c0208c02017,0xdf1ba0f3e1b0e082,0xf1df8b55912df702,0x1222df1303b3b30a,0x1511b11b2e1a3f00,0x118d118d3b18d015,0x1b21ab0218dab18d,0x3b3b00e1b55a0f1b,0xab01bab11b001b10,0x100103b3b07abab0,0x16abab060d62dfab,0xab0201ebf0e72df0,0xb88606abcc08c020,0x1e682b82b582df2,0x2e6622df610010aa,0x16616161616ff1df,0x52df0e6161161166,0x661f68626216621e,0x4b64b610010aa02e,0xe1661611e67672e6,0x6265150f72df5a03,0x4c3e7202656a620e,0x28c0e2ce1df556b7,0x822df6b1001228c,0x6fe2102df6b8c08c,0x54c775e2f52df8c0,0x71227270e20e75,0xc250e20e70707717,0xe62df8ca10a01228,0xe212215e2658c060,0x682df7887c9af7c0,0xe1df55802df84c87,0x922df1e2fd72df1d,0x5252727202df8c8c,0x2df7c7c27c127c12,0x87c27c7c2062df16,0x74c1891df78554c8,0x5f72df51787814c8,0x258c5f62df681df1,0xfb02df74b771b70e,0xe7ee1df961df382d,0xdff6f482df322df1,0xee7182df04fe7df1,0x1dfdbf582df282df,0x22110e7682df7778,0x170e11b1e12131e1,0xb1e1221e140e140e,0x5e1221121e1212c3,0xe4ab0ab01babab10,0x1401fe1ab2e11e01,0xe103b3b03e41b42e,0x226dab7e11e411b1,0x771e1b0e02646640,0xc02df4b1bed1b71b,0x1e3b206d8b2626fb,0x66dab1530301520,0xbab0ab01b0eab006,0x551df0ab0e01e6a,0xe1b61b027f0ab0e,0x66d06d0e6a82df66,0xb1b66d066d566d3b,0x3b3b00e1b66eded1,0x606563b6050050,0xfb69440fbf0b82df,0x6c0e266060226226,0x24cd4b774bbc1df6,0x6603e69144120b0b,0x1e40b0bcd1e42b2b,0x1e460b604661b62b,0xc42b640e61e462b,0x1e0b200e62e40b44,0x2bfbfb2626fbfb20,0x50e04b2b7dc7dc4b,0xb00b00b001530301,0xdc02b2bfb066fbf,0xd92df1e00e6062b,0xb0b0fb0b0b085f,0xb92df000b6600b0b,0x6fb52e62b62b00b0,0xe0b660b0c0b6fb0,0x2e411e46060b5005,0xb2bfbfb2626fbfb1,0xa4bd44b2b70c70c4,0xe42a00f8cf00f1c2,0xc2b2bfbfb66fbfb3,0xf1cabd3e42b2b0c0,0x4a751df651df0a2d,0xe462b62b00fe4fb4,0xa3e40c46fba6fba1,0xc1e60c0c4e4a2b0c,0x1b71b5c6c4b2b0c6,0xc5e45e0b1b41b41b,0xe0c1b2b0c1b660c0,0xb3e43e0b1b3e41b0,0x60b0b1e40c462b62,0xb41b440c1e460c0b,0xb0b0bde40b2e41e0,0x9007b6b7b6b6caa6,0x6b20e03b0b90b0,0xb0b03b6b3b6b6c,0x40b0b0410f0b90b9,0x92df3b0b6b3b040b,0xb1e0b7b4d1c63b63,0x4040e0b1b3b3b2b3,0x6fb91e40040b3b99,0xb7971b1b9fb6c262,0xb90b0b204041b1,0xb066fb9143434142,0xb0e03e4ab0901b9a,0xe461b61b3e400b00,0x4fb1e46fb0b60b01,0x2fe400b0b03e41b4,0x5b5b2d6c55112df0,0xe43300e43003406c,0xe00e402d0432df10,0x44d05e437f40440,0x1e4770df606592df,0x92df403e41b002b0,0xdf226b44041e044c,0x3b220408776bcc1,0x40e3012203b03b3b,0xb330330192df0941,0xe406b06bed1df06,0xe044010f0010f1e0,0x403b3b0010f00ab0,0xb00e47b606692df0,0x9e41b002b0403b3,0x12df6b0e401e40b4,0xb86bdc1df1c25252,0xdf41440481c76b77,0xb414434103df3c92,0xd1df6b3030292df6,0x2b1df050532df6bf,0xe403e42d06b02d6b,0x7b52d010f010f003,0x2df892df4b5f5e45,0xf7e4f4f45e1f0079,0x6b0b9e47b007b4f4,0x1bec1df6caa712df,0x1e0b200b0b21e03e,0x1e0ba1ba1b6c006b,0xf92dfab010f0e0b0,0xf000a2dfdbabab00,0xe0b03e0b1b0bac5,0x1babab001bab01b,0xb0400b00b0b01b0,0xf00ab0b00b000b4,0xdf0c9f0ab0e00b01,0xc1df6c55912dfd02,0x303b3b304043e1bf,0x451b51b0e410e414,0x2af3b3bd92df01e,0x2a2dfab4f8f1e4,0x3b3b03e41b4abab,0xabab001bab41b1e4,0x4410f00ab0002fe4,0xb2121c12df90e1ab,0xb8797eb4b93c1dfe,0xb90b0b204432e44,0x832df91134341120,0x80df0893b1df01e1,0xb05e480680df96,0x8111e4110b00b00b,0x1df0b10b01414181,0x3e484132f11411c5,0x4411e4144100b0b0,0xd12dfb12df11e411,0xf4b84c1df2c1df11,0xb1e44b8680df680d,0xb1414181814411e0,0x11411d51df0b10b0,0x4411e0b3e484187f,0xe411e4114411e41,0x6c4b9fb6c2626fb9,0x9442420e44b2b797,0x4341420b0b90b0b2,0xc2b9fb6c66fb9143,0xb90b0b93e42b2b96,0xb1e462b62b3e40b0,0x44fb1e46fb0b60b0,0x3300fe41e0b3e40c,0x33b0e33b32320e31,0xe32340e340e33b0e,0xe1932df022e32322,0x35e4005b0e080e01,0x33b1e314141818de,0xf09fe33e4841e343,0x18189e34b2e31c1d,0x41e34332c1e31414,0x2df90e402fe33e48,0xb3b4b93b3b262602,0x442420e43b3b793,0x343414200b90b0b2,0x2b93b066a32df914,0xb00b003e43b090,0x60b01e462b62b3e4,0xe47b444d1e463b0b,0x21e302fe400b0b03,0xe12213118e2df011,0x60e100e102e12120,0x803e130030e100e1,0x3100e10e3035e0,0x7e13131330303003,0x33113313e5851133,0xe102e12120e10e31,0xc0112300e140e100,0x1232213112213112,0xe303130035e0806e,0x511331131e137e10,0x3003133130033e58,0x2df01e3131331331,0x70e04b0e0262672,0x14231e0234412e40,0xe066d32df0141e3,0xe3431e033e41e02b,0xd06031e462b62b41,0xe45b0df440334434,0x3343443433430033,0xd22df01e3434334,0xf0e070e04b0e0202,0x440023004040192d,0xdf01023231020310,0x30ec5e07b2e0e32,0xb5b5b7b01e30032e,0xe03bcecec9a2df7,0xb7b0033ba2df033b,0x7b5b7b7b5bea2df7,0xb0e0303300303b03,0xf01e303033033033,0x70e080e02020e22d,0x10e04040292df0e0,0xe0f32df1e01020e3,0x301e300ec5e07b2,0x2df7b5b5b7b000e3,0x33ca2df0bcececaa,0x7b7b0033da2df0e0,0x7b5b7b7b5bfa2df,0x307b03030e0337b,0x330b2df0881df03,0x66462ab204ab0030,0xb01babab066fbab2,0xab1e00e606abab0a,0x67f0ab0e0851df0,0xe1bfb6c2626fbfb,0x1e3b21e01b1b71b7,0xb61b1b1530301520,0x6fb06fb66fb61b61,0xb1b6fb06fb56fb3b,0x503b3b00e1b660c1,0x60e06563b60500,0x2dfa6b00cf01b2df,0x20b0b77220a0a071,0xa3e21e720b0e2cd2,0x6a600a6064b2dfcd,0xcd1e20b1e27a33eb,0xb21f0b74e20c2df,0x43c2dfcd0b2e720b,0xcd1211fcd240b40b,0x5050912df5cd13cf,0xcd14cd30f4488550,0xb3b31151b58440e1,0x368b2dfcd5133133,0x510e4152d6563353,0x252522c2dfcd5545,0x74b74b8b0e4a0f48,0xf2cd24e44c2dfcd4,0xf277220506bcd411,0x11fcd9a2df211f11,0x53b252e2575724cd,0xf54140e3510e23b2,0x656335336eb2df11,0x72444c478e241e27,0x2e23e424422e7427,0xe505212df522121,0x1e48877885522550,0xf11f11faa2df1441,0x25570e5850e4ad1d,0x4134203df354110e,0xc0e53535fb2df541,0x1241221e42252524,0x2e44c48425525525,0x10e4178781cb0e41,0x2df1c12df10e22e4,0xb1df3e1ab102e1d1,0xb5e11e0b1e43e814,0x12130e120e170e14,0x21e1212c0b1e1221,0xb0e145e180e12211,0xe0b3e4842e145e10,0xb0e141e11e41e11,0x6266fb61e16c2df1,0x52df6042df62620e,0x43e0b3e43e2b2e6a,0x2e4246670e64b64e,0x343414260b0e6262,0xb3e63e41e62b614,0x3e42b0e462e463af,0xe6262600fe41e0b,0xb01babab604e6062,0x40b0e00b03e4ab0a,0x2e4246670e61b64e,0x14262c0b1e622662,0x63e41e61b6143434,0xf41b0e463e42e606,0xfe400b0b02e488,0xe18080883e13003,0x310660b11571df10,0xb0b30b0b310b113,0x12123ff2df10b123,0x24e13131330b3631,0x4b172e1333e120e1,0x3110e0b660b80b11,0x110e3630e10e3183,0xf2e080e0118d03e3,0xe313e3031e0d92d,0x18183320e32ee33b,0x2df38d2e38d31515,0x5a0f882320e3238c,0xe34b2e35b35b5b85,0xe362e3ac2df2e372,0x700203e21e31315,0xe32321e31e21e41e,0xe210e310e310e310,0xc8e24227ee22c234,0xe23e4742e2430e22,0xe212e31e21e3131,0x702e2b52df20de23,0x200e21e0e92df2e0,0x70e070e02021e01e,0x4e26a1df04040e0,0x5e272103030100e2,0xf77204e22c5e270f,0xe21e00e27222e7c0,0x2fe20221e022c1,0xdfabab0ab07abab2,0x22ab2e2ab0ab0f92,0xf4b721f6e72021e0,0xf8b4a4a4b2df2b2d,0xc2df0e22c4e25a1d,0xf2271e218b30301c,0xc2df0e22c8e20c2d,0xe721f772e2ec2dff,0x2df1e27007271e22,0x2df60e22c22a000d,0x2df2142df202e602,0x1e473b73b772e2c5,0x670e6762421e41e2,0x143434140e26ce26,0x244e22c5e245e272,0x241e21e41e23e474,0x1bd41410e24221e4,0x880e18d0118d8b1,0xbd0e0daf03e4808b,0x8b4410e41bd44041,0xd8b4414414141a0f,0x14141818218d0218,0x8b704b818d4d18d0,0xf0bd0205e44b07,0xb1e4084d03e48420,0x1c7070773e20eb0e,0x2bd1e2bd0a00a2df,0xdbaaeb21f2e7203e,0x10bd01eb0e200f22,0xc2dfbdde27a1dfeb,0x71e22e721f775e2e,0xdfdb1e20e7070772,0xe0bd224abd0404d2,0xe00e20220db07221,0xbeb21f7eb2e7231,0x1011e23b23c2db0b,0xe28a1df0eb1010e0,0xdb72035e2fc2df02,0x4db700770077277,0xe200f02202a00eb4,0x141df30bd301101,0x21e43e73e21440e1,0x2df4d2200f200f0e,0x2bd4d00f3cbd3c7a,0x14414c74410e4124,0x3e4740dfe211e244,0x240e25e7227270e2,0xbd441411225e4224,0x5b0888d0118d8b11,0xe30e13300333e480,0x141a0f8b4410e410,0x41818bd0e4314434,0x8d8b38d3c18d3141,0x85b33e484218d323,0x344375b4b3734b83,0x323bd3230e434344,0x7070773e2144100f,0x2200f200f0e21e4,0x2bd000f3bd3ba2df,0x14414c74410e4123,0x4740dfe21241e244,0x737377227270e23e,0x434344224240e20e,0xc227c7c14411220e,0xa2df1e48877887c7,0x7c418d1df00f00f8,0x414414c4c4410e41,0x7c7c242427270e24,0x478783e48427c7c2,0x7c7c227c7c14411e,0xfca2df1e4887788,0xe417c41bd1df00f0,0xe24414414c4c4410,0x7c27c7c242427270,0x11e478783e48427c,0x1e71e45e71177144,0x4414414141744741,0x7417717714141717,0xf3e77e21e41e73e4,0xdf14d1df0b0b492d,0xf3e22cee2147f8d2,0x77297f09f7e21c2d,0xb117710e70b0bb0f,0xcc2cc204eb22e150,0xcc11d52dfcc242df,0xa2df1c805b088cc0,0x13300337d1df0501,0xb4b80e31bd13bd31,0x55b2dfeb4b875b75,0x3b3c234a1df1c454,0xbd0e322cc1233b3c,0x51c15cc1813d8213,0x33ccc3c3c1cc311c,0xd881a7f3cc0e3cc1,0x385b3991df5b8553,0xf33133133c531331,0x31cf3ad2d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=[[w4,w44,w1,w2,w0,w5,w3],[w4,w45,w1,w2,w0,w5,w3],[w4,w7,w1,w2,w0,w5,w3],[w4,w7,w1,w2,w0,w3],[w4,w7,w1,w2,w0,w3,w8],[w4,w1,w23,w0,w5,w53,w3],[w4,w1,w23,w0,w5,w3,w38],[w4,w1,w23,w0,w5,w3,w8],[w4,w1,w23,w0,w3,w8],[w4,w1,w23,w98,w5,w3],[w4,w1,w23,w5,w3,w18],[w4,w1,w2,w150,w0,w5,w3],[w4,w1,w2,w95,w0,w5,w3],[w4,w1,w2,w30,w0,w5,w53,w3],[w4,w1,w2,w243,w0,w5,w3],[w4,w1,w2,w47,w0,w5,w3],[w4,w1,w2,w96,w0,w5,w3],[w4,w1,w2,w22,w0,w5,w3],[w4,w1,w2,w22,w0,w3,w8],[w4,w1,w2,w0,w5,w3,w66],[w4,w1,w2,w0,w5,w3,w152],[w4,w1,w2,w0,w5,w3,w86],[w4,w1,w2,w0,w5,w3,w39],[w4,w1,w2,w0,w5,w3,w61],[w4,w1,w2,w0,w5,w3,w252],[w4,w1,w2,w0,w109,w3],[w4,w1,w2,w0,w181,w3],[w4,w1,w2,w0,w111,w3],[w4,w1,w2,w0,w133,w3],[w4,w1,w2,w0,w112,w3],[w4,w1,w2,w0,w3,w251],[w4,w1,w2,w0,w3,w38,w8],[w4,w1,w2,w0,w3,w185],[w4,w1,w2,w0,w3,w8],[w4,w1,w2,w0,w18,w8],[w312,w1,w2,w0,w5,w3],[w170,w1,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 588) (nx := stop_x_7) (decHints stop_P 2997 [0xdab0e1214028d2ab,0xab01b0eab001018,0x3ab0ab02a2dfabab,0x311ab331ab133003,0xa0f1b71b771e1b0e,0x458b2df6b2df4b1b,0x31e3b233a1df8b45,0xb2131bf0e3228d12,0x1512c2df510e1b11,0x8d3b18c2df38d38d,0xb144f38d0e38d133,0xb3b30e1b55a0f1b1,0x33b3b311b331b133,0x32cf3ed2df331331,0x342df602e6722df6,0x2b0880e611e52df6,0xe3133130031e480,0xe144246670e64b6,0xe32241230b0e6232,0xe41461612b621360,0x4134af0b0e616310,0x461f4841e5f360e3,0x3443133130b0b32e,0xfd2df40b33143341,0xd22dfa22df4343,0x2442df200e91df9b,0xdf7070772e2f52df,0x222c22c0e2050692,0xf4b74c6e72321331,0xf9b4545eb2df9b2d,0xde212422c2e21a1d,0xe22c3e2f60df5e27,0x54c77254f35e22c0,0x3371227270e20e75,0x13a31222c250e217,0xfb22df12e22c1e2a,0x7c9a1dfd91df0e2d,0x7c22062df7c542df,0xf55792df8877880e,0x2c157f2e2df15d1d,0x2df4c875e2df780e,0x5c7c7c10a1df55ab,0x57c257c2724c71e2,0xf7c17c27c12e80df,0xdf78554c882f5fb7,0x2df5114c874c1a91,0xdfc22df981df153e,0x7c00f91df9b00e22,0x7c22162df7c642df,0x50892df8070887c0,0xc32c3da2df013310,0x2df7880e3cd1df02,0x2df4c84c8775c76e,0x1df9b4545fb2dfbb,0x24c76e233417c12a,0x12e80df57c257c27,0xc30e28bf37c3327c,0x8554c88222c32c32,0x2c19b339b1b91df7,0x34e2df31772c3738,0x3531e2df2ca81df1,0x1b7721f1b1e2552c,0xb1b3e0b1e1b9b0e,0x1e1b2e0b1b1e0b1b,0xf5e0b21f0b78b78b,0x71b1b6721f1b0bd0,0xb721f40f721fdb6,0x21f2e1b4b1b2e0b7,0xf1b5e0bdb8b40f8b,0xb40b40e0b40bae2d,0xb0b1b0e0b40f1e0,0xcf0e1b41b0e0bd0f,0x80e1b55a0f1b41b4,0x5b1b1b41b3e41e1b,0x58582e41b1e41e1b,0xf7b5a0f5b1e4a0f4,0x5a0f1b4a0f1e45a0,0xb87b841b4651b1b6,0x4a0f2e1b4b1b1e45,0x1b5e41b1b00fe45b,0xb44d0f1b0b0e1b0b,0x4c7b84c7b554c4c1,0xf0bd0f0e0b7b2e48,0xea2df7b1e40b0bd0,0x8581b7bd0f5b1b5b,0x4c0b50e0b1e44c45,0x654c9b44c1e40b0b,0xb4c0e0b474654c5b,0x4b80e44c440b0b80,0xc0b444c9b4b84c5b,0xe2dfd0f3e40b9e45,0x4c0b4e40b40b9e4c,0xe484c4c84c4c554c,0xffa2df1e46d1df2,0x4c45858dd1dfd0fd,0x54c4c54c4c44c5e4,0xc84c80e44c0e45c4,0xe2df2e40f2df1e44,0xe1b6688f1b0b3e4d,0xb62b1e41e0b41b43,0xb60b0b1e488f462,0x488f4488f1e4688f,0x1fee45c0b3e41e0b,0x50f861f50f6661f6,0x8681b6e41e0b861f,0xf1e4661f0b60b0b6,0xe41e0b1e461f4461,0x40f2df40b0e461f2,0x2e0262df04e40b2e,0xcbe040204022e0dc,0xb71df020e0a7bad,0xd2df002c1e01e0b2,0xbdc0b1e04b076e03,0xb7e02e0b9e2df0,0xde01030301022e02,0xbabab0ab0562dfab,0x40b2040bab0ab01,0xab000b0e00b000b2,0xdf3b2dfa1ba1b2e0,0xdf0b2a5af6c2a4b2,0xb02c0e0b01e0b3c2,0xe1ba9bf004d2dfd,0xe2df0b1b0b70e1b7,0x1b01b0e0b02e0ba,0x1db201e0b21e01b0,0xb01e0b016c3030,0x62df00b02c000b1e,0xe303000b2e0ad07,0xd2df3c02470df2eb,0xbad78b7eb0eb1010,0x330eb5b0083c00e0,0xe010122003b03c2,0xb00bc71df0eb101,0xe13311e00b330404,0x71df100e18080884,0xe1331300302e4112,0x1131e133e120e125,0x3e484114b172e133,0x1121e31833113883,0x2213112213112c3b,0x10e343134430e123,0x62df942df3131331,0x5b02dad7b1df0508,0x1e4992df4e4142d0,0xeb55b52d43343003,0x5971df30f255b2df,0xf3c59c2df31d2e42,0xbeb4c7f33443061d,0xb75b4bad75b4beb4,0xb32e4be2df41d47e,0x3b3c21e3433435b5,0xe43141e314233b3c,0xb34343341e3433c0,0x1babab0ab0d62dfa,0x302e414e4ab0ab0,0xb2df51b51b433430,0x5871df6c258b2df7,0xac2df31e44c2df42,0x9f33443161df3b3b,0x41b470e1b70e1b42,0x341b334433b3b33e,0x141e314231e3b21e,0xf34343341e343443,0xb1df050e62dfd42d,0xf82df2d05b02d7b8,0x71dfdb00192df,0xd433432c000b31e4,0x5eb2dfcb2df55b52,0xb31e425671dfdb2,0xb2d4d7f334432c0e,0xf49c475b4bdb75b4,0x432c0e0b32e4ce2d,0x312e421e34caf334,0x4314423220b31424,0x44330b3434430b1e,0xf62dfe42df343433,0x5b02d7b9b1df050,0xdb00292df092df2d,0xdf04332e400171df,0xdf55b52d02c330b2,0x71dfdb25fb2dfdb2,0xdf2c439f333e4257,0xdb75b82d52c331e2,0x4e4de2df49c475b8,0x32c2c332d2c49c33,0x4235c3af2df3140e,0x433bf2df3432e414,0x2df00b43440e3434,0x3a2df2e05b2e027,0xe322e302e300e31e,0xbdb5c2df1e5b1320,0x5d2df332c1e3dafd,0x5b20e3237d2df2e3,0x32c332e5bee2df5b,0x1e372e34b2e35b1e,0xf2df2e32f2df332c,0xe322e32c1e342e34,0xb0e011cc02e32321,0x9e31e04a2df2e01,0xb11b2320e3233133,0x3cc333c1e3151511,0x3d1b1b20e323cc2e,0xe34b31b6e30e1b55,0x42e35f2df6e37372,0x72df02e320e324e3,0x46e31e41e01b2e03,0x31e451b51b42e313,0x39d2df2e34333c1e,0xe4fe2df41b420e32,0x372e34b31b346e32,0x1e312e342e342e37,0x2e320e322e3003df,0xa2df2e080e0118d0,0xe32324e304e31e05,0x1e31515181831320,0xe323ab2e38d333c,0x2e35b5b855a0f882,0xdf6e372e34b2e35b,0x320e324e342e38f2,0x1e05b2e0672df02e,0xb12e342e342e31e4,0x4333c1e31e455b55,0xb420e323dd2df2e3,0x2e34b2e342e33e45,0x1e312e342e342e37,0x2e320e322e3103df,0xe31e41e080661166,0xe31414161602e306,0x420e32342e343361,0x4b34b6e32e461f48,0xe322e342e37372e3,0x22e3203df1e31320,0x72dff42df2e320e3,0x7b3b88bb1df3b117,0x1814411e0b1e483b,0x12c0b10b0b141418,0xe0b3e4841e7f1141,0xe4114411e414411,0xabab011872dfab12,0x411e01e4ab0ab01b,0x2df0141411b11b14,0x106f114112c3b1bc,0xe4103b3b03e41b4,0x120e4114411e411b,0x1df011b72df252df,0x11e01e4807b088cb,0x2df2c14141818144,0x4149f114112c01dc,0xe414412c002c3e48,0x27c7c120e4114411,0x1e483b73b887c3b2,0x2424272714411e3b,0x7c124122c3b27c2c,0xe4173b3b2c3e4842,0xe41410e411e414c0,0x11c72df352df1e20,0x83b7b3b88eb1df3b,0x4181814411e3b1e4,0x12c3b11d2df2c141,0xc3e4841221df1141,0x3b0df0e412c3b3b2,0x120e41410e411e41,0x50a92df7070773e2,0x5b0f7706fe213310,0x213313e213310e75,0xe011e72df022c2e,0x4e313e3433e41e08,0x2df2e34314141818,0xe32e2df320e323ed,0x72e382e3433e4841,0x7c2ee342e34346e3,0x2df8070887c0227c,0x270330133100b0b9,0xc27c327c120b2527,0xb0b4c8822c327c7,0x733815c335c15c78,0xb339f2df0b130b31,0x887c0227c7c0e20,0x27033013311e4807,0xc2c27c3241242427,0xc33413e48422c327,0x3344134317332c15,0x50f72df452df0e24,0xcb05b0cbcbfb1df0,0x55b5cb03304332e4,0xe2df4433fd2df2e4,0xf0f4572f333e2df4,0x334c44c3e40f2df4,0xf2df1e45b335b0e4,0x2df320e35c34433b,0x11b11bde31b2e388,0x41e34332c1e31414,0xab00fe342e33e41b,0xb01babab011982df,0x1b14411e01e4ab0a,0xdf0b10b0141411b1,0x41b41cbf11411261,0x11e4144100b0b03e,0x11e41144]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := (stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 293 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w17,w4,w1,w2,w0,w5,w3],[w10,w4,w1,w2,w0,w5],[w10,w4,w1,w2,w0,w5,w3],[w55,w4,w1,w2,w0,w5,w3],[w24,w4,w1,w2,w0,w3],[w35,w4,w1,w2,w0,w5,w3],[w37,w4,w1,w2,w0,w5,w3],[w37,w4,w1,w2,w0,w3],[w99,w4,w1,w2,w0,w5,w3],[w115,w4,w1,w2,w0,w5,w3],[w72,w4,w1,w2,w0,w5,w3],[w116,w4,w1,w2,w0,w5,w3],[w12,w4,w1,w2,w0,w5,w3],[w21,w4,w1,w0,w5,w3],[w15,w4,w1,w2,w0,w5,w3],[w15,w1,w2,w0,w5,w3],[w29,w4,w1,w2,w0,w5,w3],[w102,w4,w1,w2,w0,w5,w3],[w6,w4,w1,w2,w0,w5,w3],[w6,w1,w2,w0,w5,w3],[w11,w4,w1,w2,w0,w5,w3],[w76,w4,w1,w2,w0,w5,w3],[w4,w33,w1,w2,w0,w5,w3],[w4,w49,w1,w2,w0,w3],[w4,w25,w1,w2,w0,w5],[w4,w25,w1,w2,w0,w5,w3],[w4,w1,w23,w0,w5,w3],[w4,w1,w2,w30,w0,w5,w3],[w4,w1,w2,w0,w98,w5,w3],[w4,w1,w2,w0,w5,w53,w3],[w4,w1,w2,w0,w5,w134,w3],[w4,w1,w2,w0,w5,w3,w38],[w4,w1,w2,w0,w5,w3,w18],[w4,w1,w2,w0,w5,w3,w8],[w4,w1,w2,w0,w3,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 293) (nx := stop_x_8) (decHints stop_P 3382 [0xfd6f232cc15f30e4,0x35c798f1b4b39b1d,0x4453f34b4b93f5b7,0x32c3239c1df82f43,0x73f63fabab3232c,0x3d01b03d1ba6f0cc,0x33b6f04425fc6f,0xb1b3d4ab4ab34433,0x3c35f3cc4483fcc1,0x4f1f33d2f4386f3c,0x96f1b3d44e6f3d3d,0x433c43433435b1b3,0x62f3c2f3e2f33433,0x4b75f4b04f43f14f,0x2f95fad0df4b774b,0x6fd1f47f45f285fa,0x4b771e4b224b4b27,0xf213fc3f37ff3f4b,0x24b24b2727207fb8,0xb4b70e4b24b224b2,0x65f57f22772e3f74,0x91df1ab3ab115f32,0xf34b173714b3441d,0x1bf28c1df14341f6,0x292f2c05f32c35c2,0x700e4b0224b4b2e,0x23f12002044a8f4b,0x272702f1f1f32bf3,0x44b124b224b22425,0x74b440e4b41e275f,0x14b3734b1277217f,0xf367f327f123c427,0xf24f77f322d3f1f2,0xf303f3b3f55f22a5,0x324f6f344ab34453,0x3232e473444b3442,0xd8f4bf443232c34,0x42d05b02d2d3bf05,0x55b52d433430031e,0x443c8f3c55bf31e4,0xe46bf401f44f2f33,0x3401f334435b5b32,0x23434331e4344344,0x8b1df0e25c25c25c,0xc5c0b2425c725c72,0x4f22c5fb5fbd1df5,0x8f5c5c775c5cc1f3,0x274c2f87f4e8f44f,0x55f2d5f42427bf27,0x75c4432f5c5c2b3f,0x2c3b0e22e45c745c,0x7002c3bca1df01e2,0x2c3b4b4b0073b5c,0xabab05c1df040b4,0xf54f402c0dc1df04,0xc0705c1be5f022b7,0x22f5f00b09bf8bf5,0x7f27271e02ab2ab0,0x19f22c225c220b2c,0xf5c5c207f02711df,0x1b3b25c75c0b0b29,0xb0b5c27005c1b23b,0x22c020b00abf22c0,0x273e2ab0e22c205c,0x43e240e22c0e270e,0x73b73b775e22c0e2,0xc22c0e23b0b0b49f,0x5c8e23b3c3b4d222,0xe20e70b0b4b778e2,0xc22c0e21e7227270,0xe20b3c0b321df222,0xc222c22c2c0e22c0,0x22c22c22c27274b5,0x24b4b292f2c8d1df,0x121df4b4b771e4b2,0x9f221dfe7fd7fcbf,0x4b24b272706f86f5,0x70e4b24b4b24b4b2,0xdf74b74bbbf74b4b,0x2c0b39fc8fdbf421,0xb1e22c2e0bab2e0b,0xe20b0b70e0b2c0e0,0xf69f442c0e0b2e40,0x73b5c5c33f3b2216,0xc0e0b20b440b5c3b,0x420b272743c3b422,0x3c2f7f422c220b22,0xe0b440b5c0b265f,0x42245c7422c0e0b2,0x40b22c0b21e42424,0xf3341dd1dfab3341,0xf31e241a91df991d,0xb33415c73341ba1d,0xf2c43434143414b4,0x2f21df28f0e2bd1d,0x21e480708818f02,0xc224242727133120,0x84203f324122c225,0x15c334123b3b23e4,0x2243224134312442,0xf42420e4091df0e4,0xb4b1e45c71e47a1d,0xf5e420e40b421e44,0x1b231dfab6689f79,0x4ab2e42bab1bab2b,0x1e461b62b1e43e0b,0x3f1e46d7f0b60b0b,0x41e0b3e4ea0df44c,0x44891df0e4ab03fe,0x24b4b1e45c71e44b,0x4b4b5e422440b42e,0x21e44b4b771e4b22,0xe24427271e420b0b,0x4b424424b220b241,0x20b0b22e44b44b42,0x4424421e424421e4,0xf0e41ed1dfab0e41,0xdf12121418af691d,0x4b0e415c70e416a1,0x3d1df0b44210e44b,0xcffbf4415c20e41,0x70df88ebf731df11,0x11e0b1e488c70dfc,0x10b0b14141818144,0x841d3f1141139f0b,0x411e414411e0b3e4,0xb741441cf40b413e,0xb0e4b1e75c1b75c1,0xb9fa9f475c40b770,0xb1b44c9f2cf1b77,0x3cf496f1b40b5c1b,0xf40bbbf775c0b744,0xb40b4e3f17f7141d,0xe245c0b4cf5c3e40,0xab07abab04babab0,0xdfab404abab01bab,0x4022ab02c0221a1,0x4babab40ab0ec1df,0xab01bab2ab0e2d9f,0xab0941dfabab07ab,0xab022ab0231dfab,0xa6f0ab08cf022e5f,0x4b24b1b2721b7ab0,0xb024b4b24b224b22,0x1b71b1b74b1b1b24,0x3b3b27001b23b3b2,0xe9f02731df009cf2,0x4bab4bd9f4b034f2,0xab051dfab4b1bab7,0xafab2ab151df2f9f,0x4b2724b7e41dfab0,0x4b24b224b224b24b,0xb4b70e4b24b4b24b,0x274b74b27722cf74,0xf1afacf233f251df,0x651df551df2ebf3b,0x2abab00e418fc1f2,0x7abab0a81dfab20,0x91dfabab1babab,0xc1df04420ab02c02,0xb0ab0ccfab44ab0f,0xe40eab0ab01baba,0xab040f5f0ab004ab,0x6d442af1e1b4b6f0,0xf40e7f3b3bc51df0,0xaf1b1b413f00d51d,0x3b3b00e1b444af3,0x61df03e40b404004,0x212141ab0e4e8f00,0xe415c70e41981df1,0x4210e410e414b1b0,0x15c20e414d1df2c4,0xabab011161dfab44,0x411e01e4ab0ab01b,0x141411b11b4ab1e,0x1141106f3b1261df,0x3b3b03e41b4102f,0x4114411e411b0e41,0xf74b4b0eab0e211e,0x1df1e4b775c7c71d,0x31df4571df38f96,0x1df22661df461df4,0xe61df222c09f2c67,0x5fb2f0d1df871df4,0xbab224b2ab24dcf1,0xb0e7ab4b1bd9f4ba,0xfab171df071df4ba,0xb22ccfab89f79f68,0xdf22b7f54f181dfa,0x63f481dfabecf271,0x4b2727161dfab73f,0x4b4b24b224b224b2,0x74b4b70e4b24b4b2,0xdf274b74b2772a9f,0xf971dffcf269f771,0xf2b71df5af2fbf4b,0xf70e4bd9f4b28fb5,0xdfa61df0e4b7881d,0xdf2561df131dfe71,0xf381df48f2a7f081,0x4b24b2727861dfe1,0x4b24b4b24b224b22,0xb9f74b4b70e4b24b,0x6f6af274b74b2772,0xcfd8f581df58f21,0xfc5f2781df681df2,0xb38fb61df0e4f21d,0xb0cbcf851df2fb2f,0xb0eab4b0c71b71b4,0xb2c44f2cf81df20,0x72f1d1df191df442,0xb171df071df4453f,0xab0c1b941dfabfba,0xabab0e4ab40cab1b,0x40b9bf8bf7afab0b,0xc425fc6f591dfab,0xbfb44b81dffb1b1b,0x121df49ffbc81df0,0xf3fa8ffbd81df40b,0x1b0c44e81df0c0c4,0xc1b40b0c1b0bc9f,0xdf291df3e40b40b4,0x41a3f0e4f8f0b391,0x417441751df12121,0xc44210e410e414b4,0x4415c20e415d1df2,0x1b8cf011ecf271df,0x4ab41e01e4801b08,0xdf0141411b18410e,0x11411221df4d1c91,0x41081b03e484123f,0xdf11e4114411e414,0x7cf5cf6ab638fc61,0x4b771e4b224b4bab,0x1df22af44b81df4b,0x483f3a1df42c7f2a,0x2e24b60e764b4b1e,0x2d1df644222ca2c6,0x224b2724b744f6f5,0x424b224b0e2444b4,0x74b441e4b24b524b,0xb4244b7427723cf,0x25a1df4a1df21e42,0x224b4b25c5c247bf,0xbc81df4b4b771e4b,0x1dfc91dfc51df0b0,0x24b5c2261df35faa,0x5c20b20b24b725c7,0x4b27275c5c2ad1df,0x4b24b4b24b4b20b2,0x4b74b5c74b0b0b0e,0xdf40b5bf0b9a1df7,0xb224b4b4341dffa1,0x44d81df4b4b771e4,0x711df0b1df2d51df,0x47b1df744b75f4b2,0x1df2b1df21e44b4b,0x2424b27276cf245b,0x4b440e4b24b224b2,0x2f7f422772141df7,0x24b4b4126f4ab441,0xf21e44b4b771e4b2,0xf43b1df441219f9a,0x15c70e414b4141d2,0x20e410e414b4b0e4,0xc242416d1df2c442,0x24b2242427270e25,0x2275f44b140e24b2,0xb4744127723e44b4,0x422412e412442414,0x5f4226b1df44b1df,0x1df4e81df7e4b41d,0xfb1df0b4af3af43c,0xb4e6f0c1df40b29f,0xb1e4b0b4b4b443e4,0xb0b5c4b4b41e4b40,0x45c0b44b4b40b4b4,0x6bf44c1df445c40b,0x2f0b2c1df1c1df44,0xacf9cf1158ffcf43,0x4188d80dfd80df88,0xf0b2e41531df4ab4,0x1181814410babfaa,0xf0b14142199f1214,0x1421df321df19a1d,0x14b47441127f1141,0xb8d80df0b3e4844,0x4210e41da0df0e41,0x15c20e417d1df2c4,0x668fab11e41418e4,0xb4ab0ab01babab06,0x40b0e00b04ab3e4a,0x8a1df2e461b61b1e,0x6cbf0b60b020e424,0x3c1df41b4437f1e4,0x5c472e44b41b3e4,0xb1e45c2ee400b0b,0x2181dfabbe42408f,0xabab0ab01babab02,0xab02ab2ab00b07af,0x22a1df27271e02e2,0x1dfab22c225c220b,0xb1df9af22ab022da,0xfb1df1b1b2b8f020,0x3b3b1b21b71b0b0b,0x7abab0ab01bab21b,0x1dfab20b0b27001b,0xb00aaf40bab0406c,0x4005c22c02ab2c00,0xaf771df4097f0ab0,0x3b2b2b251df3b226,0xf420b0b21e42b3b7,0x27271e4ab2e4b91d,0x1df422c220b22424,0x257f4244224422ea,0x44b420b0b23e45c4,0x42421e45c472e44b,0xe4244240b2e42e24,0xabab0ab0481dfab7,0x4591dfabab0ab01b,0xb34ab4330033ab04,0xd443a1df1e1b2e4a,0x4359f3b3baa1df38,0x1dfab42bf333b1df,0xdf1b1b2abab323ab,0x433b3b30e1b440c1,0xb3ab31bab41b331b,0xfab433433b437aba,0x1df3344ab343ac1d,0xc323ab323387f39d,0x81df971dfaba3f32,0xb05b02b2b1af0665,0x1df4433430031e42,0x462b62bab44343e9,0x33443dbf0b60b31e,0x244323bb1df4467f,0xb32e44c1df461f4,0x3434b44b4433430b,0xe430e434435c4744,0x34343cd1df40b333,0xdf5af4430b323432,0x5c5c551df022681,0x5c2044291df5c07,0x1df043345c22c02c,0xf2727ab02c3ab3f9,0x2c22c25c22424a1d,0xc277f324b1df45c2,0xc5c222c322cb1df2,0x5c25c75c441c1df5,0x335c45c22c3b2c3b,0xc2772c3734b2c45c,0xb430b34422c0b445,0x2442c343bc1df2c0,0xe2443435c5c2242,0x9f7c7c781dfb71df,0x4c5c5c4c4c651dfe,0xf4061df44391df4c,0xc2c0a1df4e2f9d1d,0xdf7c5c5c4c361df2,0xf7c6b1df47c445a1,0xdb1dfeb1df4a5f24,0x1df4c4c7c92f2c2c,0x5c4c44cf5c4c442c,0xf445c2c2c4c44c4c,0xc4cc1df1cf44cd1d,0xe5c42]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 35 = stop_d_9.length := rfl
def stop_d_10:=[[w4,w1,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 35) (nx := stop_x_9) (decHints stop_P 71 [0x96f86f4b4b73f63f,0xfc6f4b4b5c5c4b4b,0x43fa3f5ca6f72f82,0x4bb6f76f98f25f5c,0x5f5c4b53f4b83f1e,0x2fd6f4bb2f62f4b3,0xe6f0e4bd1f05f4bd,0xb5c4bc2f5c4b4b5c,0xe2f5c5c4b5c4b5c4,0x92fad0df93f5ce1f,0xa2f5c45ff6f5cf1f,351]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8416230225116985480
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 10]⟩, ⟨.and, [3, 11]⟩, ⟨.not, [4]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [10, 15]⟩, ⟨.not, [12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 3) (p1 := 19) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127259__k13

theorem PEqualNP.Outside.V_meta_127259__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416230225116985480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8416230225116985480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127259__k13.upper, PEqualNP.Outside.V_meta_127259__k13.lower⟩
